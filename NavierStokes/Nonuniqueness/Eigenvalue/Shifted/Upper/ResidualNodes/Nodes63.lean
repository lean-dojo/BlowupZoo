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
# The residual pairings of the upper family at the nodes 945 to 959

For every node `j` of this range, `nodeLit945` to `nodeLit959` store the packed pairings of the 25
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
