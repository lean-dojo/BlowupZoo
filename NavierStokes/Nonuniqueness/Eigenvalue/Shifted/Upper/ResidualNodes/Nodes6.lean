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
# The residual pairings of the upper family at the nodes 180 to 209

For every node `j` of this range, `nodeLit180` to `nodeLit209` store the packed pairings of the 25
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

/-- The packed pairings at the node `180`. -/
def nodeLit180 : ℕ := precomputed% 26775 0x44d91e6ca5043a39
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 180)
    (fun v ↦ residualKernel.profStage1 v 180) 180)

/-- The check of the node `180`. -/
theorem nodeLit180_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 180)
      (fun v ↦ residualKernel.profStage1 v 180) 180 nodeLit180 = true := by
  decide +kernel

/-- The packed pairings at the node `181`. -/
def nodeLit181 : ℕ := precomputed% 26775 0x1eea67ed8352b999
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 181)
    (fun v ↦ residualKernel.profStage1 v 181) 181)

/-- The check of the node `181`. -/
theorem nodeLit181_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 181)
      (fun v ↦ residualKernel.profStage1 v 181) 181 nodeLit181 = true := by
  decide +kernel

/-- The packed pairings at the node `182`. -/
def nodeLit182 : ℕ := precomputed% 26775 0x1c714cf7328fb277
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 182)
    (fun v ↦ residualKernel.profStage1 v 182) 182)

/-- The check of the node `182`. -/
theorem nodeLit182_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 182)
      (fun v ↦ residualKernel.profStage1 v 182) 182 nodeLit182 = true := by
  decide +kernel

/-- The packed pairings at the node `183`. -/
def nodeLit183 : ℕ := precomputed% 26775 0xd0dfcf4919b065c4
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 183)
    (fun v ↦ residualKernel.profStage1 v 183) 183)

/-- The check of the node `183`. -/
theorem nodeLit183_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 183)
      (fun v ↦ residualKernel.profStage1 v 183) 183 nodeLit183 = true := by
  decide +kernel

/-- The packed pairings at the node `184`. -/
def nodeLit184 : ℕ := precomputed% 26775 0x2454a56649572e92
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 184)
    (fun v ↦ residualKernel.profStage1 v 184) 184)

/-- The check of the node `184`. -/
theorem nodeLit184_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 184)
      (fun v ↦ residualKernel.profStage1 v 184) 184 nodeLit184 = true := by
  decide +kernel

/-- The packed pairings at the node `185`. -/
def nodeLit185 : ℕ := precomputed% 26775 0x518996b23b61c9d9
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 185)
    (fun v ↦ residualKernel.profStage1 v 185) 185)

/-- The check of the node `185`. -/
theorem nodeLit185_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 185)
      (fun v ↦ residualKernel.profStage1 v 185) 185 nodeLit185 = true := by
  decide +kernel

/-- The packed pairings at the node `186`. -/
def nodeLit186 : ℕ := precomputed% 26775 0x0dab8ead70cad8a4
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 186)
    (fun v ↦ residualKernel.profStage1 v 186) 186)

/-- The check of the node `186`. -/
theorem nodeLit186_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 186)
      (fun v ↦ residualKernel.profStage1 v 186) 186 nodeLit186 = true := by
  decide +kernel

/-- The packed pairings at the node `187`. -/
def nodeLit187 : ℕ := precomputed% 26775 0xa2924dcf64c2c3b0
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 187)
    (fun v ↦ residualKernel.profStage1 v 187) 187)

/-- The check of the node `187`. -/
theorem nodeLit187_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 187)
      (fun v ↦ residualKernel.profStage1 v 187) 187 nodeLit187 = true := by
  decide +kernel

/-- The packed pairings at the node `188`. -/
def nodeLit188 : ℕ := precomputed% 26775 0x6c30ab5eeec060b6
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 188)
    (fun v ↦ residualKernel.profStage1 v 188) 188)

/-- The check of the node `188`. -/
theorem nodeLit188_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 188)
      (fun v ↦ residualKernel.profStage1 v 188) 188 nodeLit188 = true := by
  decide +kernel

/-- The packed pairings at the node `189`. -/
def nodeLit189 : ℕ := precomputed% 26775 0x1f40ece0d49eeac8
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 189)
    (fun v ↦ residualKernel.profStage1 v 189) 189)

/-- The check of the node `189`. -/
theorem nodeLit189_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 189)
      (fun v ↦ residualKernel.profStage1 v 189) 189 nodeLit189 = true := by
  decide +kernel

/-- The packed pairings at the node `190`. -/
def nodeLit190 : ℕ := precomputed% 26775 0xcb4ce2d3bbd5e550
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 190)
    (fun v ↦ residualKernel.profStage1 v 190) 190)

/-- The check of the node `190`. -/
theorem nodeLit190_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 190)
      (fun v ↦ residualKernel.profStage1 v 190) 190 nodeLit190 = true := by
  decide +kernel

/-- The packed pairings at the node `191`. -/
def nodeLit191 : ℕ := precomputed% 26775 0x19d4785048dbba38
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 191)
    (fun v ↦ residualKernel.profStage1 v 191) 191)

/-- The check of the node `191`. -/
theorem nodeLit191_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 191)
      (fun v ↦ residualKernel.profStage1 v 191) 191 nodeLit191 = true := by
  decide +kernel

/-- The packed pairings at the node `192`. -/
def nodeLit192 : ℕ := precomputed% 26775 0xc31bcfd96616030e
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 192)
    (fun v ↦ residualKernel.profStage1 v 192) 192)

/-- The check of the node `192`. -/
theorem nodeLit192_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 192)
      (fun v ↦ residualKernel.profStage1 v 192) 192 nodeLit192 = true := by
  decide +kernel

/-- The packed pairings at the node `193`. -/
def nodeLit193 : ℕ := precomputed% 26775 0xcf44026c94327190
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 193)
    (fun v ↦ residualKernel.profStage1 v 193) 193)

/-- The check of the node `193`. -/
theorem nodeLit193_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 193)
      (fun v ↦ residualKernel.profStage1 v 193) 193 nodeLit193 = true := by
  decide +kernel

/-- The packed pairings at the node `194`. -/
def nodeLit194 : ℕ := precomputed% 26775 0x12826e31695cd492
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 194)
    (fun v ↦ residualKernel.profStage1 v 194) 194)

/-- The check of the node `194`. -/
theorem nodeLit194_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 194)
      (fun v ↦ residualKernel.profStage1 v 194) 194 nodeLit194 = true := by
  decide +kernel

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
