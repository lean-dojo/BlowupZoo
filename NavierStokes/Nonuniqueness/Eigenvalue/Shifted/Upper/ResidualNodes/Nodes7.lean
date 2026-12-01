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
# The residual pairings of the upper family at the nodes 210 to 239

For every node `j` of this range, `nodeLit210` to `nodeLit239` store the packed pairings of the 25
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

/-- The packed pairings at the node `210`. -/
def nodeLit210 : ℕ := precomputed% 26775 0xf73a1097e772d0f5
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 210)
    (fun v ↦ residualKernel.profStage1 v 210) 210)

/-- The check of the node `210`. -/
theorem nodeLit210_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 210)
      (fun v ↦ residualKernel.profStage1 v 210) 210 nodeLit210 = true := by
  decide +kernel

/-- The packed pairings at the node `211`. -/
def nodeLit211 : ℕ := precomputed% 26775 0xa281990bf63bb811
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 211)
    (fun v ↦ residualKernel.profStage1 v 211) 211)

/-- The check of the node `211`. -/
theorem nodeLit211_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 211)
      (fun v ↦ residualKernel.profStage1 v 211) 211 nodeLit211 = true := by
  decide +kernel

/-- The packed pairings at the node `212`. -/
def nodeLit212 : ℕ := precomputed% 26775 0x6b6fc8a5a0c278d9
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 212)
    (fun v ↦ residualKernel.profStage1 v 212) 212)

/-- The check of the node `212`. -/
theorem nodeLit212_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 212)
      (fun v ↦ residualKernel.profStage1 v 212) 212 nodeLit212 = true := by
  decide +kernel

/-- The packed pairings at the node `213`. -/
def nodeLit213 : ℕ := precomputed% 26775 0xf629690b79978150
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 213)
    (fun v ↦ residualKernel.profStage1 v 213) 213)

/-- The check of the node `213`. -/
theorem nodeLit213_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 213)
      (fun v ↦ residualKernel.profStage1 v 213) 213 nodeLit213 = true := by
  decide +kernel

/-- The packed pairings at the node `214`. -/
def nodeLit214 : ℕ := precomputed% 26775 0xe0ff614d3f162bcc
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 214)
    (fun v ↦ residualKernel.profStage1 v 214) 214)

/-- The check of the node `214`. -/
theorem nodeLit214_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 214)
      (fun v ↦ residualKernel.profStage1 v 214) 214 nodeLit214 = true := by
  decide +kernel

/-- The packed pairings at the node `215`. -/
def nodeLit215 : ℕ := precomputed% 26775 0x81deba4d2968372b
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 215)
    (fun v ↦ residualKernel.profStage1 v 215) 215)

/-- The check of the node `215`. -/
theorem nodeLit215_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 215)
      (fun v ↦ residualKernel.profStage1 v 215) 215 nodeLit215 = true := by
  decide +kernel

/-- The packed pairings at the node `216`. -/
def nodeLit216 : ℕ := precomputed% 26775 0xda9c7c89c31b2291
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 216)
    (fun v ↦ residualKernel.profStage1 v 216) 216)

/-- The check of the node `216`. -/
theorem nodeLit216_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 216)
      (fun v ↦ residualKernel.profStage1 v 216) 216 nodeLit216 = true := by
  decide +kernel

/-- The packed pairings at the node `217`. -/
def nodeLit217 : ℕ := precomputed% 26775 0xc8106d2cfd9ebad6
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 217)
    (fun v ↦ residualKernel.profStage1 v 217) 217)

/-- The check of the node `217`. -/
theorem nodeLit217_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 217)
      (fun v ↦ residualKernel.profStage1 v 217) 217 nodeLit217 = true := by
  decide +kernel

/-- The packed pairings at the node `218`. -/
def nodeLit218 : ℕ := precomputed% 26775 0x6f01f2ef63ae85fa
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 218)
    (fun v ↦ residualKernel.profStage1 v 218) 218)

/-- The check of the node `218`. -/
theorem nodeLit218_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 218)
      (fun v ↦ residualKernel.profStage1 v 218) 218 nodeLit218 = true := by
  decide +kernel

/-- The packed pairings at the node `219`. -/
def nodeLit219 : ℕ := precomputed% 26775 0x8d5baf5f28e0102e
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 219)
    (fun v ↦ residualKernel.profStage1 v 219) 219)

/-- The check of the node `219`. -/
theorem nodeLit219_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 219)
      (fun v ↦ residualKernel.profStage1 v 219) 219 nodeLit219 = true := by
  decide +kernel

/-- The packed pairings at the node `220`. -/
def nodeLit220 : ℕ := precomputed% 26775 0x1058aa2ef5994915
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 220)
    (fun v ↦ residualKernel.profStage1 v 220) 220)

/-- The check of the node `220`. -/
theorem nodeLit220_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 220)
      (fun v ↦ residualKernel.profStage1 v 220) 220 nodeLit220 = true := by
  decide +kernel

/-- The packed pairings at the node `221`. -/
def nodeLit221 : ℕ := precomputed% 26775 0x225f65399f43b2af
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 221)
    (fun v ↦ residualKernel.profStage1 v 221) 221)

/-- The check of the node `221`. -/
theorem nodeLit221_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 221)
      (fun v ↦ residualKernel.profStage1 v 221) 221 nodeLit221 = true := by
  decide +kernel

/-- The packed pairings at the node `222`. -/
def nodeLit222 : ℕ := precomputed% 26775 0x725b62ce2615fdc3
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 222)
    (fun v ↦ residualKernel.profStage1 v 222) 222)

/-- The check of the node `222`. -/
theorem nodeLit222_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 222)
      (fun v ↦ residualKernel.profStage1 v 222) 222 nodeLit222 = true := by
  decide +kernel

/-- The packed pairings at the node `223`. -/
def nodeLit223 : ℕ := precomputed% 26775 0x9a547db3c4101c38
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 223)
    (fun v ↦ residualKernel.profStage1 v 223) 223)

/-- The check of the node `223`. -/
theorem nodeLit223_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 223)
      (fun v ↦ residualKernel.profStage1 v 223) 223 nodeLit223 = true := by
  decide +kernel

/-- The packed pairings at the node `224`. -/
def nodeLit224 : ℕ := precomputed% 26775 0xff5a5ea0cb3b3913
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 224)
    (fun v ↦ residualKernel.profStage1 v 224) 224)

/-- The check of the node `224`. -/
theorem nodeLit224_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 224)
      (fun v ↦ residualKernel.profStage1 v 224) 224 nodeLit224 = true := by
  decide +kernel

/-- The packed pairings at the node `225`. -/
def nodeLit225 : ℕ := precomputed% 26775 0x35ccf1037cc13648
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 225)
    (fun v ↦ residualKernel.profStage1 v 225) 225)

/-- The check of the node `225`. -/
theorem nodeLit225_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 225)
      (fun v ↦ residualKernel.profStage1 v 225) 225 nodeLit225 = true := by
  decide +kernel

/-- The packed pairings at the node `226`. -/
def nodeLit226 : ℕ := precomputed% 26775 0x485f37d7c5149102
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 226)
    (fun v ↦ residualKernel.profStage1 v 226) 226)

/-- The check of the node `226`. -/
theorem nodeLit226_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 226)
      (fun v ↦ residualKernel.profStage1 v 226) 226 nodeLit226 = true := by
  decide +kernel

/-- The packed pairings at the node `227`. -/
def nodeLit227 : ℕ := precomputed% 26775 0x5555e02b177377ba
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 227)
    (fun v ↦ residualKernel.profStage1 v 227) 227)

/-- The check of the node `227`. -/
theorem nodeLit227_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 227)
      (fun v ↦ residualKernel.profStage1 v 227) 227 nodeLit227 = true := by
  decide +kernel

/-- The packed pairings at the node `228`. -/
def nodeLit228 : ℕ := precomputed% 26775 0x4fb366e8cfa77bec
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 228)
    (fun v ↦ residualKernel.profStage1 v 228) 228)

/-- The check of the node `228`. -/
theorem nodeLit228_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 228)
      (fun v ↦ residualKernel.profStage1 v 228) 228 nodeLit228 = true := by
  decide +kernel

/-- The packed pairings at the node `229`. -/
def nodeLit229 : ℕ := precomputed% 26775 0x495b103a008d886d
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 229)
    (fun v ↦ residualKernel.profStage1 v 229) 229)

/-- The check of the node `229`. -/
theorem nodeLit229_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 229)
      (fun v ↦ residualKernel.profStage1 v 229) 229 nodeLit229 = true := by
  decide +kernel

/-- The packed pairings at the node `230`. -/
def nodeLit230 : ℕ := precomputed% 26775 0x2dae6d2216e86ded
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 230)
    (fun v ↦ residualKernel.profStage1 v 230) 230)

/-- The check of the node `230`. -/
theorem nodeLit230_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 230)
      (fun v ↦ residualKernel.profStage1 v 230) 230 nodeLit230 = true := by
  decide +kernel

/-- The packed pairings at the node `231`. -/
def nodeLit231 : ℕ := precomputed% 26775 0xa68d5fb32bb470de
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 231)
    (fun v ↦ residualKernel.profStage1 v 231) 231)

/-- The check of the node `231`. -/
theorem nodeLit231_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 231)
      (fun v ↦ residualKernel.profStage1 v 231) 231 nodeLit231 = true := by
  decide +kernel

/-- The packed pairings at the node `232`. -/
def nodeLit232 : ℕ := precomputed% 26775 0x48bfb46d5e55fe81
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 232)
    (fun v ↦ residualKernel.profStage1 v 232) 232)

/-- The check of the node `232`. -/
theorem nodeLit232_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 232)
      (fun v ↦ residualKernel.profStage1 v 232) 232 nodeLit232 = true := by
  decide +kernel

/-- The packed pairings at the node `233`. -/
def nodeLit233 : ℕ := precomputed% 26775 0x4a864562b6d2bb39
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 233)
    (fun v ↦ residualKernel.profStage1 v 233) 233)

/-- The check of the node `233`. -/
theorem nodeLit233_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 233)
      (fun v ↦ residualKernel.profStage1 v 233) 233 nodeLit233 = true := by
  decide +kernel

/-- The packed pairings at the node `234`. -/
def nodeLit234 : ℕ := precomputed% 26775 0xd34e59405edd2005
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 234)
    (fun v ↦ residualKernel.profStage1 v 234) 234)

/-- The check of the node `234`. -/
theorem nodeLit234_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 234)
      (fun v ↦ residualKernel.profStage1 v 234) 234 nodeLit234 = true := by
  decide +kernel

/-- The packed pairings at the node `235`. -/
def nodeLit235 : ℕ := precomputed% 26775 0x1d8011476cc508a0
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 235)
    (fun v ↦ residualKernel.profStage1 v 235) 235)

/-- The check of the node `235`. -/
theorem nodeLit235_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 235)
      (fun v ↦ residualKernel.profStage1 v 235) 235 nodeLit235 = true := by
  decide +kernel

/-- The packed pairings at the node `236`. -/
def nodeLit236 : ℕ := precomputed% 26775 0x52f7fecbeb3d451c
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 236)
    (fun v ↦ residualKernel.profStage1 v 236) 236)

/-- The check of the node `236`. -/
theorem nodeLit236_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 236)
      (fun v ↦ residualKernel.profStage1 v 236) 236 nodeLit236 = true := by
  decide +kernel

/-- The packed pairings at the node `237`. -/
def nodeLit237 : ℕ := precomputed% 26775 0x424c76186d22688c
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 237)
    (fun v ↦ residualKernel.profStage1 v 237) 237)

/-- The check of the node `237`. -/
theorem nodeLit237_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 237)
      (fun v ↦ residualKernel.profStage1 v 237) 237 nodeLit237 = true := by
  decide +kernel

/-- The packed pairings at the node `238`. -/
def nodeLit238 : ℕ := precomputed% 26775 0x4215714e45cc5a42
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 238)
    (fun v ↦ residualKernel.profStage1 v 238) 238)

/-- The check of the node `238`. -/
theorem nodeLit238_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 238)
      (fun v ↦ residualKernel.profStage1 v 238) 238 nodeLit238 = true := by
  decide +kernel

/-- The packed pairings at the node `239`. -/
def nodeLit239 : ℕ := precomputed% 26775 0x1f97e2b581576aab
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 239)
    (fun v ↦ residualKernel.profStage1 v 239) 239)

/-- The check of the node `239`. -/
theorem nodeLit239_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 239)
      (fun v ↦ residualKernel.profStage1 v 239) 239 nodeLit239 = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.Shifted.Upper
