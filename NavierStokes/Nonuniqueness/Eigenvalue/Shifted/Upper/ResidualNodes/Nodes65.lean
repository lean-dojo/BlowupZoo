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
# The residual pairings of the upper family at the nodes 975 to 989

For every node `j` of this range, `nodeLit975` to `nodeLit989` store the packed pairings of the 25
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

/-- The packed pairings at the node `975`. -/
def nodeLit975 : ℕ := precomputed% 26775 0x06ce5d4a10e6c91e
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 975)
    (fun v ↦ residualKernel.profStage1 v 975) 975)

/-- The check of the node `975`. -/
theorem nodeLit975_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 975)
      (fun v ↦ residualKernel.profStage1 v 975) 975 nodeLit975 = true := by
  decide +kernel

/-- The packed pairings at the node `976`. -/
def nodeLit976 : ℕ := precomputed% 26775 0xb87cbb85155413d1
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 976)
    (fun v ↦ residualKernel.profStage1 v 976) 976)

/-- The check of the node `976`. -/
theorem nodeLit976_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 976)
      (fun v ↦ residualKernel.profStage1 v 976) 976 nodeLit976 = true := by
  decide +kernel

/-- The packed pairings at the node `977`. -/
def nodeLit977 : ℕ := precomputed% 26775 0x3f8e32568d5c37eb
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 977)
    (fun v ↦ residualKernel.profStage1 v 977) 977)

/-- The check of the node `977`. -/
theorem nodeLit977_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 977)
      (fun v ↦ residualKernel.profStage1 v 977) 977 nodeLit977 = true := by
  decide +kernel

/-- The packed pairings at the node `978`. -/
def nodeLit978 : ℕ := precomputed% 26775 0x05bbf274593a3549
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 978)
    (fun v ↦ residualKernel.profStage1 v 978) 978)

/-- The check of the node `978`. -/
theorem nodeLit978_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 978)
      (fun v ↦ residualKernel.profStage1 v 978) 978 nodeLit978 = true := by
  decide +kernel

/-- The packed pairings at the node `979`. -/
def nodeLit979 : ℕ := precomputed% 26775 0x4b80258671279f72
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 979)
    (fun v ↦ residualKernel.profStage1 v 979) 979)

/-- The check of the node `979`. -/
theorem nodeLit979_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 979)
      (fun v ↦ residualKernel.profStage1 v 979) 979 nodeLit979 = true := by
  decide +kernel

/-- The packed pairings at the node `980`. -/
def nodeLit980 : ℕ := precomputed% 26775 0xd70be16e28abdcbd
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 980)
    (fun v ↦ residualKernel.profStage1 v 980) 980)

/-- The check of the node `980`. -/
theorem nodeLit980_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 980)
      (fun v ↦ residualKernel.profStage1 v 980) 980 nodeLit980 = true := by
  decide +kernel

/-- The packed pairings at the node `981`. -/
def nodeLit981 : ℕ := precomputed% 26775 0x8fd5e563732833cd
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 981)
    (fun v ↦ residualKernel.profStage1 v 981) 981)

/-- The check of the node `981`. -/
theorem nodeLit981_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 981)
      (fun v ↦ residualKernel.profStage1 v 981) 981 nodeLit981 = true := by
  decide +kernel

/-- The packed pairings at the node `982`. -/
def nodeLit982 : ℕ := precomputed% 26775 0x90a05ba70b11ce70
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 982)
    (fun v ↦ residualKernel.profStage1 v 982) 982)

/-- The check of the node `982`. -/
theorem nodeLit982_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 982)
      (fun v ↦ residualKernel.profStage1 v 982) 982 nodeLit982 = true := by
  decide +kernel

/-- The packed pairings at the node `983`. -/
def nodeLit983 : ℕ := precomputed% 26775 0x7606d83db0384e37
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 983)
    (fun v ↦ residualKernel.profStage1 v 983) 983)

/-- The check of the node `983`. -/
theorem nodeLit983_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 983)
      (fun v ↦ residualKernel.profStage1 v 983) 983 nodeLit983 = true := by
  decide +kernel

/-- The packed pairings at the node `984`. -/
def nodeLit984 : ℕ := precomputed% 26775 0x7093559c9ac8b685
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 984)
    (fun v ↦ residualKernel.profStage1 v 984) 984)

/-- The check of the node `984`. -/
theorem nodeLit984_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 984)
      (fun v ↦ residualKernel.profStage1 v 984) 984 nodeLit984 = true := by
  decide +kernel

/-- The packed pairings at the node `985`. -/
def nodeLit985 : ℕ := precomputed% 26775 0xed3a534bbd81011e
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 985)
    (fun v ↦ residualKernel.profStage1 v 985) 985)

/-- The check of the node `985`. -/
theorem nodeLit985_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 985)
      (fun v ↦ residualKernel.profStage1 v 985) 985 nodeLit985 = true := by
  decide +kernel

/-- The packed pairings at the node `986`. -/
def nodeLit986 : ℕ := precomputed% 26775 0x0c1bc63a84cd03d6
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 986)
    (fun v ↦ residualKernel.profStage1 v 986) 986)

/-- The check of the node `986`. -/
theorem nodeLit986_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 986)
      (fun v ↦ residualKernel.profStage1 v 986) 986 nodeLit986 = true := by
  decide +kernel

/-- The packed pairings at the node `987`. -/
def nodeLit987 : ℕ := precomputed% 26775 0x09c41cb951a44947
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 987)
    (fun v ↦ residualKernel.profStage1 v 987) 987)

/-- The check of the node `987`. -/
theorem nodeLit987_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 987)
      (fun v ↦ residualKernel.profStage1 v 987) 987 nodeLit987 = true := by
  decide +kernel

/-- The packed pairings at the node `988`. -/
def nodeLit988 : ℕ := precomputed% 26775 0x4f84853595b43377
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 988)
    (fun v ↦ residualKernel.profStage1 v 988) 988)

/-- The check of the node `988`. -/
theorem nodeLit988_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 988)
      (fun v ↦ residualKernel.profStage1 v 988) 988 nodeLit988 = true := by
  decide +kernel

/-- The packed pairings at the node `989`. -/
def nodeLit989 : ℕ := precomputed% 26775 0x1b56ad9a7be914b6
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 989)
    (fun v ↦ residualKernel.profStage1 v 989) 989)

/-- The check of the node `989`. -/
theorem nodeLit989_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 989)
      (fun v ↦ residualKernel.profStage1 v 989) 989 nodeLit989 = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.Shifted.Upper
