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
# The residual pairings of the lower family at the nodes 240 to 254

For every node `j` of this range, `nodeLit240` to `nodeLit254` store the packed pairings of the 25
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

/-- The packed pairings at the node `240`. -/
def nodeLit240 : ℕ := precomputed% 26775 0x007346c70080602d
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 240)
    (fun v ↦ residualKernel.profStage1 v 240) 240)

/-- The check of the node `240`. -/
theorem nodeLit240_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 240)
      (fun v ↦ residualKernel.profStage1 v 240) 240 nodeLit240 = true := by
  decide +kernel

/-- The packed pairings at the node `241`. -/
def nodeLit241 : ℕ := precomputed% 26775 0x10d21eb20dc63d08
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 241)
    (fun v ↦ residualKernel.profStage1 v 241) 241)

/-- The check of the node `241`. -/
theorem nodeLit241_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 241)
      (fun v ↦ residualKernel.profStage1 v 241) 241 nodeLit241 = true := by
  decide +kernel

/-- The packed pairings at the node `242`. -/
def nodeLit242 : ℕ := precomputed% 26775 0x572a30668dff178e
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 242)
    (fun v ↦ residualKernel.profStage1 v 242) 242)

/-- The check of the node `242`. -/
theorem nodeLit242_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 242)
      (fun v ↦ residualKernel.profStage1 v 242) 242 nodeLit242 = true := by
  decide +kernel

/-- The packed pairings at the node `243`. -/
def nodeLit243 : ℕ := precomputed% 26775 0x15ece6f1d24a69d3
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 243)
    (fun v ↦ residualKernel.profStage1 v 243) 243)

/-- The check of the node `243`. -/
theorem nodeLit243_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 243)
      (fun v ↦ residualKernel.profStage1 v 243) 243 nodeLit243 = true := by
  decide +kernel

/-- The packed pairings at the node `244`. -/
def nodeLit244 : ℕ := precomputed% 26775 0xf3fb48bd66cf7fc4
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 244)
    (fun v ↦ residualKernel.profStage1 v 244) 244)

/-- The check of the node `244`. -/
theorem nodeLit244_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 244)
      (fun v ↦ residualKernel.profStage1 v 244) 244 nodeLit244 = true := by
  decide +kernel

/-- The packed pairings at the node `245`. -/
def nodeLit245 : ℕ := precomputed% 26775 0xd7717b803a5b422b
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 245)
    (fun v ↦ residualKernel.profStage1 v 245) 245)

/-- The check of the node `245`. -/
theorem nodeLit245_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 245)
      (fun v ↦ residualKernel.profStage1 v 245) 245 nodeLit245 = true := by
  decide +kernel

/-- The packed pairings at the node `246`. -/
def nodeLit246 : ℕ := precomputed% 26775 0x941f91790281e63b
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 246)
    (fun v ↦ residualKernel.profStage1 v 246) 246)

/-- The check of the node `246`. -/
theorem nodeLit246_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 246)
      (fun v ↦ residualKernel.profStage1 v 246) 246 nodeLit246 = true := by
  decide +kernel

/-- The packed pairings at the node `247`. -/
def nodeLit247 : ℕ := precomputed% 26775 0xf9d3bf95694c34dc
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 247)
    (fun v ↦ residualKernel.profStage1 v 247) 247)

/-- The check of the node `247`. -/
theorem nodeLit247_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 247)
      (fun v ↦ residualKernel.profStage1 v 247) 247 nodeLit247 = true := by
  decide +kernel

/-- The packed pairings at the node `248`. -/
def nodeLit248 : ℕ := precomputed% 26775 0x4a7798810ef9b440
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 248)
    (fun v ↦ residualKernel.profStage1 v 248) 248)

/-- The check of the node `248`. -/
theorem nodeLit248_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 248)
      (fun v ↦ residualKernel.profStage1 v 248) 248 nodeLit248 = true := by
  decide +kernel

/-- The packed pairings at the node `249`. -/
def nodeLit249 : ℕ := precomputed% 26775 0xd113ee2a55d033ad
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 249)
    (fun v ↦ residualKernel.profStage1 v 249) 249)

/-- The check of the node `249`. -/
theorem nodeLit249_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 249)
      (fun v ↦ residualKernel.profStage1 v 249) 249 nodeLit249 = true := by
  decide +kernel

/-- The packed pairings at the node `250`. -/
def nodeLit250 : ℕ := precomputed% 26775 0x0a1c6ba2dbbdc237
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 250)
    (fun v ↦ residualKernel.profStage1 v 250) 250)

/-- The check of the node `250`. -/
theorem nodeLit250_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 250)
      (fun v ↦ residualKernel.profStage1 v 250) 250 nodeLit250 = true := by
  decide +kernel

/-- The packed pairings at the node `251`. -/
def nodeLit251 : ℕ := precomputed% 26775 0x7c2ee10e899a7421
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 251)
    (fun v ↦ residualKernel.profStage1 v 251) 251)

/-- The check of the node `251`. -/
theorem nodeLit251_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 251)
      (fun v ↦ residualKernel.profStage1 v 251) 251 nodeLit251 = true := by
  decide +kernel

/-- The packed pairings at the node `252`. -/
def nodeLit252 : ℕ := precomputed% 26775 0xb2e2b3412e09c079
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 252)
    (fun v ↦ residualKernel.profStage1 v 252) 252)

/-- The check of the node `252`. -/
theorem nodeLit252_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 252)
      (fun v ↦ residualKernel.profStage1 v 252) 252 nodeLit252 = true := by
  decide +kernel

/-- The packed pairings at the node `253`. -/
def nodeLit253 : ℕ := precomputed% 26775 0x4d88361533c63c5b
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 253)
    (fun v ↦ residualKernel.profStage1 v 253) 253)

/-- The check of the node `253`. -/
theorem nodeLit253_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 253)
      (fun v ↦ residualKernel.profStage1 v 253) 253 nodeLit253 = true := by
  decide +kernel

/-- The packed pairings at the node `254`. -/
def nodeLit254 : ℕ := precomputed% 26775 0x9eaf23507ccb94bd
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 254)
    (fun v ↦ residualKernel.profStage1 v 254) 254)

/-- The check of the node `254`. -/
theorem nodeLit254_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 254)
      (fun v ↦ residualKernel.profStage1 v 254) 254 nodeLit254 = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.Shifted.Lower
