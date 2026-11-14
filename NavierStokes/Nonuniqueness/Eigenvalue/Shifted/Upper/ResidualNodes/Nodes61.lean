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
# The residual pairings of the upper family at the nodes 915 to 929

For every node `j` of this range, `nodeLit915` to `nodeLit929` store the packed pairings of the 25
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

/-- The packed pairings at the node `915`. -/
def nodeLit915 : ℕ := precomputed% 26775 0x93a07d53ab806e22
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 915)
    (fun v ↦ residualKernel.profStage1 v 915) 915)

/-- The check of the node `915`. -/
theorem nodeLit915_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 915)
      (fun v ↦ residualKernel.profStage1 v 915) 915 nodeLit915 = true := by
  decide +kernel

/-- The packed pairings at the node `916`. -/
def nodeLit916 : ℕ := precomputed% 26775 0xdc5e4a35e5ca034b
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 916)
    (fun v ↦ residualKernel.profStage1 v 916) 916)

/-- The check of the node `916`. -/
theorem nodeLit916_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 916)
      (fun v ↦ residualKernel.profStage1 v 916) 916 nodeLit916 = true := by
  decide +kernel

/-- The packed pairings at the node `917`. -/
def nodeLit917 : ℕ := precomputed% 26775 0x483d3c81c125101f
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 917)
    (fun v ↦ residualKernel.profStage1 v 917) 917)

/-- The check of the node `917`. -/
theorem nodeLit917_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 917)
      (fun v ↦ residualKernel.profStage1 v 917) 917 nodeLit917 = true := by
  decide +kernel

/-- The packed pairings at the node `918`. -/
def nodeLit918 : ℕ := precomputed% 26775 0x9e0c600285c412dd
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 918)
    (fun v ↦ residualKernel.profStage1 v 918) 918)

/-- The check of the node `918`. -/
theorem nodeLit918_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 918)
      (fun v ↦ residualKernel.profStage1 v 918) 918 nodeLit918 = true := by
  decide +kernel

/-- The packed pairings at the node `919`. -/
def nodeLit919 : ℕ := precomputed% 26775 0x2b2d4345c3959334
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 919)
    (fun v ↦ residualKernel.profStage1 v 919) 919)

/-- The check of the node `919`. -/
theorem nodeLit919_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 919)
      (fun v ↦ residualKernel.profStage1 v 919) 919 nodeLit919 = true := by
  decide +kernel

/-- The packed pairings at the node `920`. -/
def nodeLit920 : ℕ := precomputed% 26775 0x029350584f45d955
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 920)
    (fun v ↦ residualKernel.profStage1 v 920) 920)

/-- The check of the node `920`. -/
theorem nodeLit920_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 920)
      (fun v ↦ residualKernel.profStage1 v 920) 920 nodeLit920 = true := by
  decide +kernel

/-- The packed pairings at the node `921`. -/
def nodeLit921 : ℕ := precomputed% 26775 0xc6b74cc5e105d23d
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 921)
    (fun v ↦ residualKernel.profStage1 v 921) 921)

/-- The check of the node `921`. -/
theorem nodeLit921_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 921)
      (fun v ↦ residualKernel.profStage1 v 921) 921 nodeLit921 = true := by
  decide +kernel

/-- The packed pairings at the node `922`. -/
def nodeLit922 : ℕ := precomputed% 26775 0x5194deae296d0c0f
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 922)
    (fun v ↦ residualKernel.profStage1 v 922) 922)

/-- The check of the node `922`. -/
theorem nodeLit922_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 922)
      (fun v ↦ residualKernel.profStage1 v 922) 922 nodeLit922 = true := by
  decide +kernel

/-- The packed pairings at the node `923`. -/
def nodeLit923 : ℕ := precomputed% 26775 0xbd9a0bed06460c0d
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 923)
    (fun v ↦ residualKernel.profStage1 v 923) 923)

/-- The check of the node `923`. -/
theorem nodeLit923_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 923)
      (fun v ↦ residualKernel.profStage1 v 923) 923 nodeLit923 = true := by
  decide +kernel

/-- The packed pairings at the node `924`. -/
def nodeLit924 : ℕ := precomputed% 26775 0xe3f53f4bd2e718e2
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 924)
    (fun v ↦ residualKernel.profStage1 v 924) 924)

/-- The check of the node `924`. -/
theorem nodeLit924_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 924)
      (fun v ↦ residualKernel.profStage1 v 924) 924 nodeLit924 = true := by
  decide +kernel

/-- The packed pairings at the node `925`. -/
def nodeLit925 : ℕ := precomputed% 26775 0x5eefc3b58f6ffbfc
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 925)
    (fun v ↦ residualKernel.profStage1 v 925) 925)

/-- The check of the node `925`. -/
theorem nodeLit925_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 925)
      (fun v ↦ residualKernel.profStage1 v 925) 925 nodeLit925 = true := by
  decide +kernel

/-- The packed pairings at the node `926`. -/
def nodeLit926 : ℕ := precomputed% 26775 0xaf26923093a8e40e
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 926)
    (fun v ↦ residualKernel.profStage1 v 926) 926)

/-- The check of the node `926`. -/
theorem nodeLit926_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 926)
      (fun v ↦ residualKernel.profStage1 v 926) 926 nodeLit926 = true := by
  decide +kernel

/-- The packed pairings at the node `927`. -/
def nodeLit927 : ℕ := precomputed% 26775 0x4749d4ea128f4971
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 927)
    (fun v ↦ residualKernel.profStage1 v 927) 927)

/-- The check of the node `927`. -/
theorem nodeLit927_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 927)
      (fun v ↦ residualKernel.profStage1 v 927) 927 nodeLit927 = true := by
  decide +kernel

/-- The packed pairings at the node `928`. -/
def nodeLit928 : ℕ := precomputed% 26775 0xf77d3db9443bca09
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 928)
    (fun v ↦ residualKernel.profStage1 v 928) 928)

/-- The check of the node `928`. -/
theorem nodeLit928_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 928)
      (fun v ↦ residualKernel.profStage1 v 928) 928 nodeLit928 = true := by
  decide +kernel

/-- The packed pairings at the node `929`. -/
def nodeLit929 : ℕ := precomputed% 26775 0x767601d2f95d8dde
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 929)
    (fun v ↦ residualKernel.profStage1 v 929) 929)

/-- The check of the node `929`. -/
theorem nodeLit929_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 929)
      (fun v ↦ residualKernel.profStage1 v 929) 929 nodeLit929 = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.Shifted.Upper
