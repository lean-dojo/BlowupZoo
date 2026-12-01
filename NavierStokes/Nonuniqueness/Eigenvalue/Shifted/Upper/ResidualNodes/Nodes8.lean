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
# The residual pairings of the upper family at the nodes 240 to 269

For every node `j` of this range, `nodeLit240` to `nodeLit269` store the packed pairings of the 25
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

/-- The packed pairings at the node `240`. -/
def nodeLit240 : ℕ := precomputed% 26775 0xfde350df244a6464
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 240)
    (fun v ↦ residualKernel.profStage1 v 240) 240)

/-- The check of the node `240`. -/
theorem nodeLit240_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 240)
      (fun v ↦ residualKernel.profStage1 v 240) 240 nodeLit240 = true := by
  decide +kernel

/-- The packed pairings at the node `241`. -/
def nodeLit241 : ℕ := precomputed% 26775 0xcd810a5e4dd52916
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 241)
    (fun v ↦ residualKernel.profStage1 v 241) 241)

/-- The check of the node `241`. -/
theorem nodeLit241_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 241)
      (fun v ↦ residualKernel.profStage1 v 241) 241 nodeLit241 = true := by
  decide +kernel

/-- The packed pairings at the node `242`. -/
def nodeLit242 : ℕ := precomputed% 26775 0xd167cbd89c7c75f5
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 242)
    (fun v ↦ residualKernel.profStage1 v 242) 242)

/-- The check of the node `242`. -/
theorem nodeLit242_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 242)
      (fun v ↦ residualKernel.profStage1 v 242) 242 nodeLit242 = true := by
  decide +kernel

/-- The packed pairings at the node `243`. -/
def nodeLit243 : ℕ := precomputed% 26775 0x76666a7d749247bc
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 243)
    (fun v ↦ residualKernel.profStage1 v 243) 243)

/-- The check of the node `243`. -/
theorem nodeLit243_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 243)
      (fun v ↦ residualKernel.profStage1 v 243) 243 nodeLit243 = true := by
  decide +kernel

/-- The packed pairings at the node `244`. -/
def nodeLit244 : ℕ := precomputed% 26775 0x0139df1c5fd173a3
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 244)
    (fun v ↦ residualKernel.profStage1 v 244) 244)

/-- The check of the node `244`. -/
theorem nodeLit244_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 244)
      (fun v ↦ residualKernel.profStage1 v 244) 244 nodeLit244 = true := by
  decide +kernel

/-- The packed pairings at the node `245`. -/
def nodeLit245 : ℕ := precomputed% 26775 0xe6186535a655ed96
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 245)
    (fun v ↦ residualKernel.profStage1 v 245) 245)

/-- The check of the node `245`. -/
theorem nodeLit245_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 245)
      (fun v ↦ residualKernel.profStage1 v 245) 245 nodeLit245 = true := by
  decide +kernel

/-- The packed pairings at the node `246`. -/
def nodeLit246 : ℕ := precomputed% 26775 0x325cedc456599062
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 246)
    (fun v ↦ residualKernel.profStage1 v 246) 246)

/-- The check of the node `246`. -/
theorem nodeLit246_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 246)
      (fun v ↦ residualKernel.profStage1 v 246) 246 nodeLit246 = true := by
  decide +kernel

/-- The packed pairings at the node `247`. -/
def nodeLit247 : ℕ := precomputed% 26775 0x216f1b55a68b675a
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 247)
    (fun v ↦ residualKernel.profStage1 v 247) 247)

/-- The check of the node `247`. -/
theorem nodeLit247_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 247)
      (fun v ↦ residualKernel.profStage1 v 247) 247 nodeLit247 = true := by
  decide +kernel

/-- The packed pairings at the node `248`. -/
def nodeLit248 : ℕ := precomputed% 26775 0x8bb9e8abfe36ccbf
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 248)
    (fun v ↦ residualKernel.profStage1 v 248) 248)

/-- The check of the node `248`. -/
theorem nodeLit248_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 248)
      (fun v ↦ residualKernel.profStage1 v 248) 248 nodeLit248 = true := by
  decide +kernel

/-- The packed pairings at the node `249`. -/
def nodeLit249 : ℕ := precomputed% 26775 0x9ed4d9c31d180c99
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 249)
    (fun v ↦ residualKernel.profStage1 v 249) 249)

/-- The check of the node `249`. -/
theorem nodeLit249_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 249)
      (fun v ↦ residualKernel.profStage1 v 249) 249 nodeLit249 = true := by
  decide +kernel

/-- The packed pairings at the node `250`. -/
def nodeLit250 : ℕ := precomputed% 26775 0x3312be429cbcc3aa
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 250)
    (fun v ↦ residualKernel.profStage1 v 250) 250)

/-- The check of the node `250`. -/
theorem nodeLit250_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 250)
      (fun v ↦ residualKernel.profStage1 v 250) 250 nodeLit250 = true := by
  decide +kernel

/-- The packed pairings at the node `251`. -/
def nodeLit251 : ℕ := precomputed% 26775 0x6a111247b06f8739
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 251)
    (fun v ↦ residualKernel.profStage1 v 251) 251)

/-- The check of the node `251`. -/
theorem nodeLit251_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 251)
      (fun v ↦ residualKernel.profStage1 v 251) 251 nodeLit251 = true := by
  decide +kernel

/-- The packed pairings at the node `252`. -/
def nodeLit252 : ℕ := precomputed% 26775 0x6080d72d4d6e0608
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 252)
    (fun v ↦ residualKernel.profStage1 v 252) 252)

/-- The check of the node `252`. -/
theorem nodeLit252_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 252)
      (fun v ↦ residualKernel.profStage1 v 252) 252 nodeLit252 = true := by
  decide +kernel

/-- The packed pairings at the node `253`. -/
def nodeLit253 : ℕ := precomputed% 26775 0x07717a6d1b2d8e9e
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 253)
    (fun v ↦ residualKernel.profStage1 v 253) 253)

/-- The check of the node `253`. -/
theorem nodeLit253_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 253)
      (fun v ↦ residualKernel.profStage1 v 253) 253 nodeLit253 = true := by
  decide +kernel

/-- The packed pairings at the node `254`. -/
def nodeLit254 : ℕ := precomputed% 26775 0x8eb858f9e68d9914
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 254)
    (fun v ↦ residualKernel.profStage1 v 254) 254)

/-- The check of the node `254`. -/
theorem nodeLit254_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 254)
      (fun v ↦ residualKernel.profStage1 v 254) 254 nodeLit254 = true := by
  decide +kernel

/-- The packed pairings at the node `255`. -/
def nodeLit255 : ℕ := precomputed% 26775 0x4072bd671610a25c
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 255)
    (fun v ↦ residualKernel.profStage1 v 255) 255)

/-- The check of the node `255`. -/
theorem nodeLit255_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 255)
      (fun v ↦ residualKernel.profStage1 v 255) 255 nodeLit255 = true := by
  decide +kernel

/-- The packed pairings at the node `256`. -/
def nodeLit256 : ℕ := precomputed% 26775 0xde7a3f9a0e9682ba
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 256)
    (fun v ↦ residualKernel.profStage1 v 256) 256)

/-- The check of the node `256`. -/
theorem nodeLit256_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 256)
      (fun v ↦ residualKernel.profStage1 v 256) 256 nodeLit256 = true := by
  decide +kernel

/-- The packed pairings at the node `257`. -/
def nodeLit257 : ℕ := precomputed% 26775 0x3206ae5523944c02
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 257)
    (fun v ↦ residualKernel.profStage1 v 257) 257)

/-- The check of the node `257`. -/
theorem nodeLit257_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 257)
      (fun v ↦ residualKernel.profStage1 v 257) 257 nodeLit257 = true := by
  decide +kernel

/-- The packed pairings at the node `258`. -/
def nodeLit258 : ℕ := precomputed% 26775 0xffc38067c2e30a3d
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 258)
    (fun v ↦ residualKernel.profStage1 v 258) 258)

/-- The check of the node `258`. -/
theorem nodeLit258_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 258)
      (fun v ↦ residualKernel.profStage1 v 258) 258 nodeLit258 = true := by
  decide +kernel

/-- The packed pairings at the node `259`. -/
def nodeLit259 : ℕ := precomputed% 26775 0x30c324f039656741
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 259)
    (fun v ↦ residualKernel.profStage1 v 259) 259)

/-- The check of the node `259`. -/
theorem nodeLit259_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 259)
      (fun v ↦ residualKernel.profStage1 v 259) 259 nodeLit259 = true := by
  decide +kernel

/-- The packed pairings at the node `260`. -/
def nodeLit260 : ℕ := precomputed% 26775 0x34f56cc49ad4c5f0
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 260)
    (fun v ↦ residualKernel.profStage1 v 260) 260)

/-- The check of the node `260`. -/
theorem nodeLit260_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 260)
      (fun v ↦ residualKernel.profStage1 v 260) 260 nodeLit260 = true := by
  decide +kernel

/-- The packed pairings at the node `261`. -/
def nodeLit261 : ℕ := precomputed% 26775 0x9f08c66c7165436a
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 261)
    (fun v ↦ residualKernel.profStage1 v 261) 261)

/-- The check of the node `261`. -/
theorem nodeLit261_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 261)
      (fun v ↦ residualKernel.profStage1 v 261) 261 nodeLit261 = true := by
  decide +kernel

/-- The packed pairings at the node `262`. -/
def nodeLit262 : ℕ := precomputed% 26775 0x768305b66c9a081e
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 262)
    (fun v ↦ residualKernel.profStage1 v 262) 262)

/-- The check of the node `262`. -/
theorem nodeLit262_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 262)
      (fun v ↦ residualKernel.profStage1 v 262) 262 nodeLit262 = true := by
  decide +kernel

/-- The packed pairings at the node `263`. -/
def nodeLit263 : ℕ := precomputed% 26775 0x6eaaa2e4065a0ca9
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 263)
    (fun v ↦ residualKernel.profStage1 v 263) 263)

/-- The check of the node `263`. -/
theorem nodeLit263_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 263)
      (fun v ↦ residualKernel.profStage1 v 263) 263 nodeLit263 = true := by
  decide +kernel

/-- The packed pairings at the node `264`. -/
def nodeLit264 : ℕ := precomputed% 26775 0x264e7f1159a32ca2
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 264)
    (fun v ↦ residualKernel.profStage1 v 264) 264)

/-- The check of the node `264`. -/
theorem nodeLit264_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 264)
      (fun v ↦ residualKernel.profStage1 v 264) 264 nodeLit264 = true := by
  decide +kernel

/-- The packed pairings at the node `265`. -/
def nodeLit265 : ℕ := precomputed% 26775 0x7de4a35ed1865e0b
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 265)
    (fun v ↦ residualKernel.profStage1 v 265) 265)

/-- The check of the node `265`. -/
theorem nodeLit265_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 265)
      (fun v ↦ residualKernel.profStage1 v 265) 265 nodeLit265 = true := by
  decide +kernel

/-- The packed pairings at the node `266`. -/
def nodeLit266 : ℕ := precomputed% 26775 0xcd7cbe0458240193
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 266)
    (fun v ↦ residualKernel.profStage1 v 266) 266)

/-- The check of the node `266`. -/
theorem nodeLit266_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 266)
      (fun v ↦ residualKernel.profStage1 v 266) 266 nodeLit266 = true := by
  decide +kernel

/-- The packed pairings at the node `267`. -/
def nodeLit267 : ℕ := precomputed% 26775 0xad3176089c257ae3
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 267)
    (fun v ↦ residualKernel.profStage1 v 267) 267)

/-- The check of the node `267`. -/
theorem nodeLit267_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 267)
      (fun v ↦ residualKernel.profStage1 v 267) 267 nodeLit267 = true := by
  decide +kernel

/-- The packed pairings at the node `268`. -/
def nodeLit268 : ℕ := precomputed% 26775 0x46fac828991eca55
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 268)
    (fun v ↦ residualKernel.profStage1 v 268) 268)

/-- The check of the node `268`. -/
theorem nodeLit268_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 268)
      (fun v ↦ residualKernel.profStage1 v 268) 268 nodeLit268 = true := by
  decide +kernel

/-- The packed pairings at the node `269`. -/
def nodeLit269 : ℕ := precomputed% 26775 0xf4deff8ace98f658
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 269)
    (fun v ↦ residualKernel.profStage1 v 269) 269)

/-- The check of the node `269`. -/
theorem nodeLit269_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 269)
      (fun v ↦ residualKernel.profStage1 v 269) 269 nodeLit269 = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.Shifted.Upper
