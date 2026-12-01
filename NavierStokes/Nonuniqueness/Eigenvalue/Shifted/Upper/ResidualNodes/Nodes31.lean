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
# The residual pairings of the upper family at the nodes 930 to 959

For every node `j` of this range, `nodeLit930` to `nodeLit959` store the packed pairings of the 25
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

/-- The packed pairings at the node `930`. -/
def nodeLit930 : ℕ := precomputed% 26775 0x3366088d914786ac
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 930)
    (fun v ↦ residualKernel.profStage1 v 930) 930)

/-- The check of the node `930`. -/
theorem nodeLit930_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 930)
      (fun v ↦ residualKernel.profStage1 v 930) 930 nodeLit930 = true := by
  decide +kernel

/-- The packed pairings at the node `931`. -/
def nodeLit931 : ℕ := precomputed% 26775 0x8cc28e43c4c98298
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 931)
    (fun v ↦ residualKernel.profStage1 v 931) 931)

/-- The check of the node `931`. -/
theorem nodeLit931_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 931)
      (fun v ↦ residualKernel.profStage1 v 931) 931 nodeLit931 = true := by
  decide +kernel

/-- The packed pairings at the node `932`. -/
def nodeLit932 : ℕ := precomputed% 26775 0x2b11e0a166670de3
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 932)
    (fun v ↦ residualKernel.profStage1 v 932) 932)

/-- The check of the node `932`. -/
theorem nodeLit932_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 932)
      (fun v ↦ residualKernel.profStage1 v 932) 932 nodeLit932 = true := by
  decide +kernel

/-- The packed pairings at the node `933`. -/
def nodeLit933 : ℕ := precomputed% 26775 0xc59330fa9075ff5d
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 933)
    (fun v ↦ residualKernel.profStage1 v 933) 933)

/-- The check of the node `933`. -/
theorem nodeLit933_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 933)
      (fun v ↦ residualKernel.profStage1 v 933) 933 nodeLit933 = true := by
  decide +kernel

/-- The packed pairings at the node `934`. -/
def nodeLit934 : ℕ := precomputed% 26775 0xfe4032fa850f9c49
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 934)
    (fun v ↦ residualKernel.profStage1 v 934) 934)

/-- The check of the node `934`. -/
theorem nodeLit934_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 934)
      (fun v ↦ residualKernel.profStage1 v 934) 934 nodeLit934 = true := by
  decide +kernel

/-- The packed pairings at the node `935`. -/
def nodeLit935 : ℕ := precomputed% 26775 0xa9ba283c94dfb301
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 935)
    (fun v ↦ residualKernel.profStage1 v 935) 935)

/-- The check of the node `935`. -/
theorem nodeLit935_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 935)
      (fun v ↦ residualKernel.profStage1 v 935) 935 nodeLit935 = true := by
  decide +kernel

/-- The packed pairings at the node `936`. -/
def nodeLit936 : ℕ := precomputed% 26775 0xc9cea5fec4d587d1
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 936)
    (fun v ↦ residualKernel.profStage1 v 936) 936)

/-- The check of the node `936`. -/
theorem nodeLit936_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 936)
      (fun v ↦ residualKernel.profStage1 v 936) 936 nodeLit936 = true := by
  decide +kernel

/-- The packed pairings at the node `937`. -/
def nodeLit937 : ℕ := precomputed% 26775 0xb656672e7f6e25c8
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 937)
    (fun v ↦ residualKernel.profStage1 v 937) 937)

/-- The check of the node `937`. -/
theorem nodeLit937_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 937)
      (fun v ↦ residualKernel.profStage1 v 937) 937 nodeLit937 = true := by
  decide +kernel

/-- The packed pairings at the node `938`. -/
def nodeLit938 : ℕ := precomputed% 26775 0x80a5198f2dbca12a
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 938)
    (fun v ↦ residualKernel.profStage1 v 938) 938)

/-- The check of the node `938`. -/
theorem nodeLit938_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 938)
      (fun v ↦ residualKernel.profStage1 v 938) 938 nodeLit938 = true := by
  decide +kernel

/-- The packed pairings at the node `939`. -/
def nodeLit939 : ℕ := precomputed% 26775 0x1b30e3cc4a2634a2
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 939)
    (fun v ↦ residualKernel.profStage1 v 939) 939)

/-- The check of the node `939`. -/
theorem nodeLit939_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 939)
      (fun v ↦ residualKernel.profStage1 v 939) 939 nodeLit939 = true := by
  decide +kernel

/-- The packed pairings at the node `940`. -/
def nodeLit940 : ℕ := precomputed% 26775 0x237793d1627e5af7
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 940)
    (fun v ↦ residualKernel.profStage1 v 940) 940)

/-- The check of the node `940`. -/
theorem nodeLit940_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 940)
      (fun v ↦ residualKernel.profStage1 v 940) 940 nodeLit940 = true := by
  decide +kernel

/-- The packed pairings at the node `941`. -/
def nodeLit941 : ℕ := precomputed% 26775 0x5c8fa8ab6749e6fd
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 941)
    (fun v ↦ residualKernel.profStage1 v 941) 941)

/-- The check of the node `941`. -/
theorem nodeLit941_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 941)
      (fun v ↦ residualKernel.profStage1 v 941) 941 nodeLit941 = true := by
  decide +kernel

/-- The packed pairings at the node `942`. -/
def nodeLit942 : ℕ := precomputed% 26775 0x1b2d764f6f7c80db
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 942)
    (fun v ↦ residualKernel.profStage1 v 942) 942)

/-- The check of the node `942`. -/
theorem nodeLit942_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 942)
      (fun v ↦ residualKernel.profStage1 v 942) 942 nodeLit942 = true := by
  decide +kernel

/-- The packed pairings at the node `943`. -/
def nodeLit943 : ℕ := precomputed% 26775 0xbf3d8a2284196274
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 943)
    (fun v ↦ residualKernel.profStage1 v 943) 943)

/-- The check of the node `943`. -/
theorem nodeLit943_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 943)
      (fun v ↦ residualKernel.profStage1 v 943) 943 nodeLit943 = true := by
  decide +kernel

/-- The packed pairings at the node `944`. -/
def nodeLit944 : ℕ := precomputed% 26775 0x2a427768fb741123
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 944)
    (fun v ↦ residualKernel.profStage1 v 944) 944)

/-- The check of the node `944`. -/
theorem nodeLit944_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 944)
      (fun v ↦ residualKernel.profStage1 v 944) 944 nodeLit944 = true := by
  decide +kernel

/-- The packed pairings at the node `945`. -/
def nodeLit945 : ℕ := precomputed% 26775 0x24a16eb5de936da4
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 945)
    (fun v ↦ residualKernel.profStage1 v 945) 945)

/-- The check of the node `945`. -/
theorem nodeLit945_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 945)
      (fun v ↦ residualKernel.profStage1 v 945) 945 nodeLit945 = true := by
  decide +kernel

/-- The packed pairings at the node `946`. -/
def nodeLit946 : ℕ := precomputed% 26775 0xe75f1ba4edcbf2c9
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 946)
    (fun v ↦ residualKernel.profStage1 v 946) 946)

/-- The check of the node `946`. -/
theorem nodeLit946_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 946)
      (fun v ↦ residualKernel.profStage1 v 946) 946 nodeLit946 = true := by
  decide +kernel

/-- The packed pairings at the node `947`. -/
def nodeLit947 : ℕ := precomputed% 26775 0xc7960cde6debca24
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 947)
    (fun v ↦ residualKernel.profStage1 v 947) 947)

/-- The check of the node `947`. -/
theorem nodeLit947_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 947)
      (fun v ↦ residualKernel.profStage1 v 947) 947 nodeLit947 = true := by
  decide +kernel

/-- The packed pairings at the node `948`. -/
def nodeLit948 : ℕ := precomputed% 26775 0xd158d32b22c02193
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 948)
    (fun v ↦ residualKernel.profStage1 v 948) 948)

/-- The check of the node `948`. -/
theorem nodeLit948_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 948)
      (fun v ↦ residualKernel.profStage1 v 948) 948 nodeLit948 = true := by
  decide +kernel

/-- The packed pairings at the node `949`. -/
def nodeLit949 : ℕ := precomputed% 26775 0xe8be26b0dec69576
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 949)
    (fun v ↦ residualKernel.profStage1 v 949) 949)

/-- The check of the node `949`. -/
theorem nodeLit949_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 949)
      (fun v ↦ residualKernel.profStage1 v 949) 949 nodeLit949 = true := by
  decide +kernel

/-- The packed pairings at the node `950`. -/
def nodeLit950 : ℕ := precomputed% 26775 0x489cbea9b483bace
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 950)
    (fun v ↦ residualKernel.profStage1 v 950) 950)

/-- The check of the node `950`. -/
theorem nodeLit950_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 950)
      (fun v ↦ residualKernel.profStage1 v 950) 950 nodeLit950 = true := by
  decide +kernel

/-- The packed pairings at the node `951`. -/
def nodeLit951 : ℕ := precomputed% 26775 0x8487d419ec41d17c
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 951)
    (fun v ↦ residualKernel.profStage1 v 951) 951)

/-- The check of the node `951`. -/
theorem nodeLit951_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 951)
      (fun v ↦ residualKernel.profStage1 v 951) 951 nodeLit951 = true := by
  decide +kernel

/-- The packed pairings at the node `952`. -/
def nodeLit952 : ℕ := precomputed% 26775 0x1e8c1d5c57b4d009
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 952)
    (fun v ↦ residualKernel.profStage1 v 952) 952)

/-- The check of the node `952`. -/
theorem nodeLit952_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 952)
      (fun v ↦ residualKernel.profStage1 v 952) 952 nodeLit952 = true := by
  decide +kernel

/-- The packed pairings at the node `953`. -/
def nodeLit953 : ℕ := precomputed% 26775 0x55ce1361f44b5f6d
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 953)
    (fun v ↦ residualKernel.profStage1 v 953) 953)

/-- The check of the node `953`. -/
theorem nodeLit953_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 953)
      (fun v ↦ residualKernel.profStage1 v 953) 953 nodeLit953 = true := by
  decide +kernel

/-- The packed pairings at the node `954`. -/
def nodeLit954 : ℕ := precomputed% 26775 0x5a98c0e1fb49dcd3
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 954)
    (fun v ↦ residualKernel.profStage1 v 954) 954)

/-- The check of the node `954`. -/
theorem nodeLit954_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 954)
      (fun v ↦ residualKernel.profStage1 v 954) 954 nodeLit954 = true := by
  decide +kernel

/-- The packed pairings at the node `955`. -/
def nodeLit955 : ℕ := precomputed% 26775 0x52d6206f667a1fbe
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 955)
    (fun v ↦ residualKernel.profStage1 v 955) 955)

/-- The check of the node `955`. -/
theorem nodeLit955_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 955)
      (fun v ↦ residualKernel.profStage1 v 955) 955 nodeLit955 = true := by
  decide +kernel

/-- The packed pairings at the node `956`. -/
def nodeLit956 : ℕ := precomputed% 26775 0x2cdfaee6eb51bfc5
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 956)
    (fun v ↦ residualKernel.profStage1 v 956) 956)

/-- The check of the node `956`. -/
theorem nodeLit956_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 956)
      (fun v ↦ residualKernel.profStage1 v 956) 956 nodeLit956 = true := by
  decide +kernel

/-- The packed pairings at the node `957`. -/
def nodeLit957 : ℕ := precomputed% 26775 0x8af1bdfb86f8fcde
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 957)
    (fun v ↦ residualKernel.profStage1 v 957) 957)

/-- The check of the node `957`. -/
theorem nodeLit957_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 957)
      (fun v ↦ residualKernel.profStage1 v 957) 957 nodeLit957 = true := by
  decide +kernel

/-- The packed pairings at the node `958`. -/
def nodeLit958 : ℕ := precomputed% 26775 0xee44e33e76d614f2
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 958)
    (fun v ↦ residualKernel.profStage1 v 958) 958)

/-- The check of the node `958`. -/
theorem nodeLit958_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 958)
      (fun v ↦ residualKernel.profStage1 v 958) 958 nodeLit958 = true := by
  decide +kernel

/-- The packed pairings at the node `959`. -/
def nodeLit959 : ℕ := precomputed% 26775 0xf27b2afac1eba103
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 959)
    (fun v ↦ residualKernel.profStage1 v 959) 959)

/-- The check of the node `959`. -/
theorem nodeLit959_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 959)
      (fun v ↦ residualKernel.profStage1 v 959) 959 nodeLit959 = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.Shifted.Upper
