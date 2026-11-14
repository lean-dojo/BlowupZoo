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
# The residual pairings of the upper family at the nodes 195 to 209

For every node `j` of this range, `nodeLit195` to `nodeLit209` store the packed pairings of the 25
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

/-- The packed pairings at the node `195`. -/
def nodeLit195 : ℕ := precomputed% 26775 0xce12cdaf3ad7ca4a
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 195)
    (fun v ↦ residualKernel.profStage1 v 195) 195)

/-- The check of the node `195`. -/
theorem nodeLit195_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 195)
      (fun v ↦ residualKernel.profStage1 v 195) 195 nodeLit195 = true := by
  decide +kernel

/-- The packed pairings at the node `196`. -/
def nodeLit196 : ℕ := precomputed% 26775 0xa76961587b452fc4
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 196)
    (fun v ↦ residualKernel.profStage1 v 196) 196)

/-- The check of the node `196`. -/
theorem nodeLit196_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 196)
      (fun v ↦ residualKernel.profStage1 v 196) 196 nodeLit196 = true := by
  decide +kernel

/-- The packed pairings at the node `197`. -/
def nodeLit197 : ℕ := precomputed% 26775 0x58eebd8494910624
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 197)
    (fun v ↦ residualKernel.profStage1 v 197) 197)

/-- The check of the node `197`. -/
theorem nodeLit197_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 197)
      (fun v ↦ residualKernel.profStage1 v 197) 197 nodeLit197 = true := by
  decide +kernel

/-- The packed pairings at the node `198`. -/
def nodeLit198 : ℕ := precomputed% 26775 0xa62c64c26de297a6
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 198)
    (fun v ↦ residualKernel.profStage1 v 198) 198)

/-- The check of the node `198`. -/
theorem nodeLit198_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 198)
      (fun v ↦ residualKernel.profStage1 v 198) 198 nodeLit198 = true := by
  decide +kernel

/-- The packed pairings at the node `199`. -/
def nodeLit199 : ℕ := precomputed% 26775 0xda7ae6679149bb8e
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 199)
    (fun v ↦ residualKernel.profStage1 v 199) 199)

/-- The check of the node `199`. -/
theorem nodeLit199_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 199)
      (fun v ↦ residualKernel.profStage1 v 199) 199 nodeLit199 = true := by
  decide +kernel

/-- The packed pairings at the node `200`. -/
def nodeLit200 : ℕ := precomputed% 26775 0x27f17f8942294667
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 200)
    (fun v ↦ residualKernel.profStage1 v 200) 200)

/-- The check of the node `200`. -/
theorem nodeLit200_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 200)
      (fun v ↦ residualKernel.profStage1 v 200) 200 nodeLit200 = true := by
  decide +kernel

/-- The packed pairings at the node `201`. -/
def nodeLit201 : ℕ := precomputed% 26775 0x66d4c3a5f680a978
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 201)
    (fun v ↦ residualKernel.profStage1 v 201) 201)

/-- The check of the node `201`. -/
theorem nodeLit201_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 201)
      (fun v ↦ residualKernel.profStage1 v 201) 201 nodeLit201 = true := by
  decide +kernel

/-- The packed pairings at the node `202`. -/
def nodeLit202 : ℕ := precomputed% 26775 0x5453f68333a581fc
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 202)
    (fun v ↦ residualKernel.profStage1 v 202) 202)

/-- The check of the node `202`. -/
theorem nodeLit202_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 202)
      (fun v ↦ residualKernel.profStage1 v 202) 202 nodeLit202 = true := by
  decide +kernel

/-- The packed pairings at the node `203`. -/
def nodeLit203 : ℕ := precomputed% 26775 0x7e02cfe98430d37d
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 203)
    (fun v ↦ residualKernel.profStage1 v 203) 203)

/-- The check of the node `203`. -/
theorem nodeLit203_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 203)
      (fun v ↦ residualKernel.profStage1 v 203) 203 nodeLit203 = true := by
  decide +kernel

/-- The packed pairings at the node `204`. -/
def nodeLit204 : ℕ := precomputed% 26775 0x9f8d7c9f35ebc7a1
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 204)
    (fun v ↦ residualKernel.profStage1 v 204) 204)

/-- The check of the node `204`. -/
theorem nodeLit204_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 204)
      (fun v ↦ residualKernel.profStage1 v 204) 204 nodeLit204 = true := by
  decide +kernel

/-- The packed pairings at the node `205`. -/
def nodeLit205 : ℕ := precomputed% 26775 0x617c9d03a388e415
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 205)
    (fun v ↦ residualKernel.profStage1 v 205) 205)

/-- The check of the node `205`. -/
theorem nodeLit205_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 205)
      (fun v ↦ residualKernel.profStage1 v 205) 205 nodeLit205 = true := by
  decide +kernel

/-- The packed pairings at the node `206`. -/
def nodeLit206 : ℕ := precomputed% 26775 0x81d7ef7d3a4c2eb2
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 206)
    (fun v ↦ residualKernel.profStage1 v 206) 206)

/-- The check of the node `206`. -/
theorem nodeLit206_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 206)
      (fun v ↦ residualKernel.profStage1 v 206) 206 nodeLit206 = true := by
  decide +kernel

/-- The packed pairings at the node `207`. -/
def nodeLit207 : ℕ := precomputed% 26775 0x5519abed8093a961
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 207)
    (fun v ↦ residualKernel.profStage1 v 207) 207)

/-- The check of the node `207`. -/
theorem nodeLit207_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 207)
      (fun v ↦ residualKernel.profStage1 v 207) 207 nodeLit207 = true := by
  decide +kernel

/-- The packed pairings at the node `208`. -/
def nodeLit208 : ℕ := precomputed% 26775 0xec84afacc21d1ae9
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 208)
    (fun v ↦ residualKernel.profStage1 v 208) 208)

/-- The check of the node `208`. -/
theorem nodeLit208_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 208)
      (fun v ↦ residualKernel.profStage1 v 208) 208 nodeLit208 = true := by
  decide +kernel

/-- The packed pairings at the node `209`. -/
def nodeLit209 : ℕ := precomputed% 26775 0xd632fd960c7f60a9
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 209)
    (fun v ↦ residualKernel.profStage1 v 209) 209)

/-- The check of the node `209`. -/
theorem nodeLit209_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 209)
      (fun v ↦ residualKernel.profStage1 v 209) 209 nodeLit209 = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.Shifted.Upper
