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
# The residual pairings of the upper family at the nodes 960 to 974

For every node `j` of this range, `nodeLit960` to `nodeLit974` store the packed pairings of the 25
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

/-- The packed pairings at the node `960`. -/
def nodeLit960 : ℕ := precomputed% 26775 0x3bb1f43cefd5d353
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 960)
    (fun v ↦ residualKernel.profStage1 v 960) 960)

/-- The check of the node `960`. -/
theorem nodeLit960_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 960)
      (fun v ↦ residualKernel.profStage1 v 960) 960 nodeLit960 = true := by
  decide +kernel

/-- The packed pairings at the node `961`. -/
def nodeLit961 : ℕ := precomputed% 26775 0xbc79661cd45c529b
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 961)
    (fun v ↦ residualKernel.profStage1 v 961) 961)

/-- The check of the node `961`. -/
theorem nodeLit961_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 961)
      (fun v ↦ residualKernel.profStage1 v 961) 961 nodeLit961 = true := by
  decide +kernel

/-- The packed pairings at the node `962`. -/
def nodeLit962 : ℕ := precomputed% 26775 0xa84c4e5e749fcdd6
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 962)
    (fun v ↦ residualKernel.profStage1 v 962) 962)

/-- The check of the node `962`. -/
theorem nodeLit962_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 962)
      (fun v ↦ residualKernel.profStage1 v 962) 962 nodeLit962 = true := by
  decide +kernel

/-- The packed pairings at the node `963`. -/
def nodeLit963 : ℕ := precomputed% 26775 0xce10677282512cf8
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 963)
    (fun v ↦ residualKernel.profStage1 v 963) 963)

/-- The check of the node `963`. -/
theorem nodeLit963_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 963)
      (fun v ↦ residualKernel.profStage1 v 963) 963 nodeLit963 = true := by
  decide +kernel

/-- The packed pairings at the node `964`. -/
def nodeLit964 : ℕ := precomputed% 26775 0x63fdc5b97e9a67f1
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 964)
    (fun v ↦ residualKernel.profStage1 v 964) 964)

/-- The check of the node `964`. -/
theorem nodeLit964_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 964)
      (fun v ↦ residualKernel.profStage1 v 964) 964 nodeLit964 = true := by
  decide +kernel

/-- The packed pairings at the node `965`. -/
def nodeLit965 : ℕ := precomputed% 26775 0x6aa76e490abc2775
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 965)
    (fun v ↦ residualKernel.profStage1 v 965) 965)

/-- The check of the node `965`. -/
theorem nodeLit965_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 965)
      (fun v ↦ residualKernel.profStage1 v 965) 965 nodeLit965 = true := by
  decide +kernel

/-- The packed pairings at the node `966`. -/
def nodeLit966 : ℕ := precomputed% 26775 0x709a1bafd000a8b1
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 966)
    (fun v ↦ residualKernel.profStage1 v 966) 966)

/-- The check of the node `966`. -/
theorem nodeLit966_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 966)
      (fun v ↦ residualKernel.profStage1 v 966) 966 nodeLit966 = true := by
  decide +kernel

/-- The packed pairings at the node `967`. -/
def nodeLit967 : ℕ := precomputed% 26775 0xfac9c953f2f42581
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 967)
    (fun v ↦ residualKernel.profStage1 v 967) 967)

/-- The check of the node `967`. -/
theorem nodeLit967_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 967)
      (fun v ↦ residualKernel.profStage1 v 967) 967 nodeLit967 = true := by
  decide +kernel

/-- The packed pairings at the node `968`. -/
def nodeLit968 : ℕ := precomputed% 26775 0x00fb7ea1046aa203
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 968)
    (fun v ↦ residualKernel.profStage1 v 968) 968)

/-- The check of the node `968`. -/
theorem nodeLit968_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 968)
      (fun v ↦ residualKernel.profStage1 v 968) 968 nodeLit968 = true := by
  decide +kernel

/-- The packed pairings at the node `969`. -/
def nodeLit969 : ℕ := precomputed% 26775 0xaacdf46ff5099a4e
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 969)
    (fun v ↦ residualKernel.profStage1 v 969) 969)

/-- The check of the node `969`. -/
theorem nodeLit969_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 969)
      (fun v ↦ residualKernel.profStage1 v 969) 969 nodeLit969 = true := by
  decide +kernel

/-- The packed pairings at the node `970`. -/
def nodeLit970 : ℕ := precomputed% 26775 0x47dc9ed33607a488
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 970)
    (fun v ↦ residualKernel.profStage1 v 970) 970)

/-- The check of the node `970`. -/
theorem nodeLit970_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 970)
      (fun v ↦ residualKernel.profStage1 v 970) 970 nodeLit970 = true := by
  decide +kernel

/-- The packed pairings at the node `971`. -/
def nodeLit971 : ℕ := precomputed% 26775 0xd020d0af41912ffc
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 971)
    (fun v ↦ residualKernel.profStage1 v 971) 971)

/-- The check of the node `971`. -/
theorem nodeLit971_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 971)
      (fun v ↦ residualKernel.profStage1 v 971) 971 nodeLit971 = true := by
  decide +kernel

/-- The packed pairings at the node `972`. -/
def nodeLit972 : ℕ := precomputed% 26775 0xf3f6e7384a840a23
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 972)
    (fun v ↦ residualKernel.profStage1 v 972) 972)

/-- The check of the node `972`. -/
theorem nodeLit972_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 972)
      (fun v ↦ residualKernel.profStage1 v 972) 972 nodeLit972 = true := by
  decide +kernel

/-- The packed pairings at the node `973`. -/
def nodeLit973 : ℕ := precomputed% 26775 0xdf40f247e3a38f37
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 973)
    (fun v ↦ residualKernel.profStage1 v 973) 973)

/-- The check of the node `973`. -/
theorem nodeLit973_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 973)
      (fun v ↦ residualKernel.profStage1 v 973) 973 nodeLit973 = true := by
  decide +kernel

/-- The packed pairings at the node `974`. -/
def nodeLit974 : ℕ := precomputed% 26775 0x09121e91e9f6984e
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 974)
    (fun v ↦ residualKernel.profStage1 v 974) 974)

/-- The check of the node `974`. -/
theorem nodeLit974_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 974)
      (fun v ↦ residualKernel.profStage1 v 974) 974 nodeLit974 = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.Shifted.Upper
