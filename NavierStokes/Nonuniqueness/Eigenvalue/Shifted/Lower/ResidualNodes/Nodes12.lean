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
# The residual pairings of the lower family at the nodes 180 to 194

For every node `j` of this range, `nodeLit180` to `nodeLit194` store the packed pairings of the 25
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

/-- The packed pairings at the node `180`. -/
def nodeLit180 : ℕ := precomputed% 26775 0x5dcd50543f4b5003
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 180)
    (fun v ↦ residualKernel.profStage1 v 180) 180)

/-- The check of the node `180`. -/
theorem nodeLit180_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 180)
      (fun v ↦ residualKernel.profStage1 v 180) 180 nodeLit180 = true := by
  decide +kernel

/-- The packed pairings at the node `181`. -/
def nodeLit181 : ℕ := precomputed% 26775 0x197f6a979c3caf66
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 181)
    (fun v ↦ residualKernel.profStage1 v 181) 181)

/-- The check of the node `181`. -/
theorem nodeLit181_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 181)
      (fun v ↦ residualKernel.profStage1 v 181) 181 nodeLit181 = true := by
  decide +kernel

/-- The packed pairings at the node `182`. -/
def nodeLit182 : ℕ := precomputed% 26775 0x9aa7a1786106cb3e
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 182)
    (fun v ↦ residualKernel.profStage1 v 182) 182)

/-- The check of the node `182`. -/
theorem nodeLit182_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 182)
      (fun v ↦ residualKernel.profStage1 v 182) 182 nodeLit182 = true := by
  decide +kernel

/-- The packed pairings at the node `183`. -/
def nodeLit183 : ℕ := precomputed% 26775 0xc93077d3bad07e40
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 183)
    (fun v ↦ residualKernel.profStage1 v 183) 183)

/-- The check of the node `183`. -/
theorem nodeLit183_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 183)
      (fun v ↦ residualKernel.profStage1 v 183) 183 nodeLit183 = true := by
  decide +kernel

/-- The packed pairings at the node `184`. -/
def nodeLit184 : ℕ := precomputed% 26775 0x87d77a387d2ec4dd
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 184)
    (fun v ↦ residualKernel.profStage1 v 184) 184)

/-- The check of the node `184`. -/
theorem nodeLit184_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 184)
      (fun v ↦ residualKernel.profStage1 v 184) 184 nodeLit184 = true := by
  decide +kernel

/-- The packed pairings at the node `185`. -/
def nodeLit185 : ℕ := precomputed% 26775 0x47e109103254994e
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 185)
    (fun v ↦ residualKernel.profStage1 v 185) 185)

/-- The check of the node `185`. -/
theorem nodeLit185_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 185)
      (fun v ↦ residualKernel.profStage1 v 185) 185 nodeLit185 = true := by
  decide +kernel

/-- The packed pairings at the node `186`. -/
def nodeLit186 : ℕ := precomputed% 26775 0xcd5912401114a683
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 186)
    (fun v ↦ residualKernel.profStage1 v 186) 186)

/-- The check of the node `186`. -/
theorem nodeLit186_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 186)
      (fun v ↦ residualKernel.profStage1 v 186) 186 nodeLit186 = true := by
  decide +kernel

/-- The packed pairings at the node `187`. -/
def nodeLit187 : ℕ := precomputed% 26775 0x31a910fa2c455aa2
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 187)
    (fun v ↦ residualKernel.profStage1 v 187) 187)

/-- The check of the node `187`. -/
theorem nodeLit187_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 187)
      (fun v ↦ residualKernel.profStage1 v 187) 187 nodeLit187 = true := by
  decide +kernel

/-- The packed pairings at the node `188`. -/
def nodeLit188 : ℕ := precomputed% 26775 0xb86d8ac9193317e2
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 188)
    (fun v ↦ residualKernel.profStage1 v 188) 188)

/-- The check of the node `188`. -/
theorem nodeLit188_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 188)
      (fun v ↦ residualKernel.profStage1 v 188) 188 nodeLit188 = true := by
  decide +kernel

/-- The packed pairings at the node `189`. -/
def nodeLit189 : ℕ := precomputed% 26775 0x0e2cb76d7e7a9f10
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 189)
    (fun v ↦ residualKernel.profStage1 v 189) 189)

/-- The check of the node `189`. -/
theorem nodeLit189_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 189)
      (fun v ↦ residualKernel.profStage1 v 189) 189 nodeLit189 = true := by
  decide +kernel

/-- The packed pairings at the node `190`. -/
def nodeLit190 : ℕ := precomputed% 26775 0x85a473929f0a2947
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 190)
    (fun v ↦ residualKernel.profStage1 v 190) 190)

/-- The check of the node `190`. -/
theorem nodeLit190_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 190)
      (fun v ↦ residualKernel.profStage1 v 190) 190 nodeLit190 = true := by
  decide +kernel

/-- The packed pairings at the node `191`. -/
def nodeLit191 : ℕ := precomputed% 26775 0x19c2990bc856219a
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 191)
    (fun v ↦ residualKernel.profStage1 v 191) 191)

/-- The check of the node `191`. -/
theorem nodeLit191_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 191)
      (fun v ↦ residualKernel.profStage1 v 191) 191 nodeLit191 = true := by
  decide +kernel

/-- The packed pairings at the node `192`. -/
def nodeLit192 : ℕ := precomputed% 26775 0x075ec7638aac916c
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 192)
    (fun v ↦ residualKernel.profStage1 v 192) 192)

/-- The check of the node `192`. -/
theorem nodeLit192_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 192)
      (fun v ↦ residualKernel.profStage1 v 192) 192 nodeLit192 = true := by
  decide +kernel

/-- The packed pairings at the node `193`. -/
def nodeLit193 : ℕ := precomputed% 26775 0x61d06607139b2b42
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 193)
    (fun v ↦ residualKernel.profStage1 v 193) 193)

/-- The check of the node `193`. -/
theorem nodeLit193_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 193)
      (fun v ↦ residualKernel.profStage1 v 193) 193 nodeLit193 = true := by
  decide +kernel

/-- The packed pairings at the node `194`. -/
def nodeLit194 : ℕ := precomputed% 26775 0xc5de900649c22b8f
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 194)
    (fun v ↦ residualKernel.profStage1 v 194) 194)

/-- The check of the node `194`. -/
theorem nodeLit194_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 194)
      (fun v ↦ residualKernel.profStage1 v 194) 194 nodeLit194 = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.Shifted.Lower
