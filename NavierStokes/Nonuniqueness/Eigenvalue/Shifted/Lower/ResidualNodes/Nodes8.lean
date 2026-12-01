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
# The residual pairings of the lower family at the nodes 240 to 269

For every node `j` of this range, `nodeLit240` to `nodeLit269` store the packed pairings of the 25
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

/-- The packed pairings at the node `255`. -/
def nodeLit255 : ℕ := precomputed% 26775 0x2ae27d3603bc2475
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 255)
    (fun v ↦ residualKernel.profStage1 v 255) 255)

/-- The check of the node `255`. -/
theorem nodeLit255_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 255)
      (fun v ↦ residualKernel.profStage1 v 255) 255 nodeLit255 = true := by
  decide +kernel

/-- The packed pairings at the node `256`. -/
def nodeLit256 : ℕ := precomputed% 26775 0x905c0dcbd37aeac2
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 256)
    (fun v ↦ residualKernel.profStage1 v 256) 256)

/-- The check of the node `256`. -/
theorem nodeLit256_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 256)
      (fun v ↦ residualKernel.profStage1 v 256) 256 nodeLit256 = true := by
  decide +kernel

/-- The packed pairings at the node `257`. -/
def nodeLit257 : ℕ := precomputed% 26775 0x8d6c06c2b68302c0
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 257)
    (fun v ↦ residualKernel.profStage1 v 257) 257)

/-- The check of the node `257`. -/
theorem nodeLit257_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 257)
      (fun v ↦ residualKernel.profStage1 v 257) 257 nodeLit257 = true := by
  decide +kernel

/-- The packed pairings at the node `258`. -/
def nodeLit258 : ℕ := precomputed% 26775 0x8f654275d2efbd49
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 258)
    (fun v ↦ residualKernel.profStage1 v 258) 258)

/-- The check of the node `258`. -/
theorem nodeLit258_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 258)
      (fun v ↦ residualKernel.profStage1 v 258) 258 nodeLit258 = true := by
  decide +kernel

/-- The packed pairings at the node `259`. -/
def nodeLit259 : ℕ := precomputed% 26775 0x495c6fe0ead1e113
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 259)
    (fun v ↦ residualKernel.profStage1 v 259) 259)

/-- The check of the node `259`. -/
theorem nodeLit259_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 259)
      (fun v ↦ residualKernel.profStage1 v 259) 259 nodeLit259 = true := by
  decide +kernel

/-- The packed pairings at the node `260`. -/
def nodeLit260 : ℕ := precomputed% 26775 0x9bf010f7861fe709
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 260)
    (fun v ↦ residualKernel.profStage1 v 260) 260)

/-- The check of the node `260`. -/
theorem nodeLit260_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 260)
      (fun v ↦ residualKernel.profStage1 v 260) 260 nodeLit260 = true := by
  decide +kernel

/-- The packed pairings at the node `261`. -/
def nodeLit261 : ℕ := precomputed% 26775 0x2491fb30f8596a56
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 261)
    (fun v ↦ residualKernel.profStage1 v 261) 261)

/-- The check of the node `261`. -/
theorem nodeLit261_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 261)
      (fun v ↦ residualKernel.profStage1 v 261) 261 nodeLit261 = true := by
  decide +kernel

/-- The packed pairings at the node `262`. -/
def nodeLit262 : ℕ := precomputed% 26775 0x56b14e6753090c18
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 262)
    (fun v ↦ residualKernel.profStage1 v 262) 262)

/-- The check of the node `262`. -/
theorem nodeLit262_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 262)
      (fun v ↦ residualKernel.profStage1 v 262) 262 nodeLit262 = true := by
  decide +kernel

/-- The packed pairings at the node `263`. -/
def nodeLit263 : ℕ := precomputed% 26775 0x8d0f04d8ff5f8ac9
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 263)
    (fun v ↦ residualKernel.profStage1 v 263) 263)

/-- The check of the node `263`. -/
theorem nodeLit263_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 263)
      (fun v ↦ residualKernel.profStage1 v 263) 263 nodeLit263 = true := by
  decide +kernel

/-- The packed pairings at the node `264`. -/
def nodeLit264 : ℕ := precomputed% 26775 0x6800df4083693191
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 264)
    (fun v ↦ residualKernel.profStage1 v 264) 264)

/-- The check of the node `264`. -/
theorem nodeLit264_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 264)
      (fun v ↦ residualKernel.profStage1 v 264) 264 nodeLit264 = true := by
  decide +kernel

/-- The packed pairings at the node `265`. -/
def nodeLit265 : ℕ := precomputed% 26775 0x77666df804bdb35d
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 265)
    (fun v ↦ residualKernel.profStage1 v 265) 265)

/-- The check of the node `265`. -/
theorem nodeLit265_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 265)
      (fun v ↦ residualKernel.profStage1 v 265) 265 nodeLit265 = true := by
  decide +kernel

/-- The packed pairings at the node `266`. -/
def nodeLit266 : ℕ := precomputed% 26775 0x714a4c5dddb74854
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 266)
    (fun v ↦ residualKernel.profStage1 v 266) 266)

/-- The check of the node `266`. -/
theorem nodeLit266_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 266)
      (fun v ↦ residualKernel.profStage1 v 266) 266 nodeLit266 = true := by
  decide +kernel

/-- The packed pairings at the node `267`. -/
def nodeLit267 : ℕ := precomputed% 26775 0xecf4a5af75a9712d
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 267)
    (fun v ↦ residualKernel.profStage1 v 267) 267)

/-- The check of the node `267`. -/
theorem nodeLit267_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 267)
      (fun v ↦ residualKernel.profStage1 v 267) 267 nodeLit267 = true := by
  decide +kernel

/-- The packed pairings at the node `268`. -/
def nodeLit268 : ℕ := precomputed% 26775 0x734acee2a32100bc
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 268)
    (fun v ↦ residualKernel.profStage1 v 268) 268)

/-- The check of the node `268`. -/
theorem nodeLit268_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 268)
      (fun v ↦ residualKernel.profStage1 v 268) 268 nodeLit268 = true := by
  decide +kernel

/-- The packed pairings at the node `269`. -/
def nodeLit269 : ℕ := precomputed% 26775 0xd04553b60a9b38db
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 269)
    (fun v ↦ residualKernel.profStage1 v 269) 269)

/-- The check of the node `269`. -/
theorem nodeLit269_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 269)
      (fun v ↦ residualKernel.profStage1 v 269) 269 nodeLit269 = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.Shifted.Lower
