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
# The residual pairings of the lower family at the nodes 210 to 239

For every node `j` of this range, `nodeLit210` to `nodeLit239` store the packed pairings of the 25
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

/-- The packed pairings at the node `210`. -/
def nodeLit210 : ℕ := precomputed% 26775 0xc23a599bca3be296
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 210)
    (fun v ↦ residualKernel.profStage1 v 210) 210)

/-- The check of the node `210`. -/
theorem nodeLit210_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 210)
      (fun v ↦ residualKernel.profStage1 v 210) 210 nodeLit210 = true := by
  decide +kernel

/-- The packed pairings at the node `211`. -/
def nodeLit211 : ℕ := precomputed% 26775 0x2e3d57bbced5ee35
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 211)
    (fun v ↦ residualKernel.profStage1 v 211) 211)

/-- The check of the node `211`. -/
theorem nodeLit211_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 211)
      (fun v ↦ residualKernel.profStage1 v 211) 211 nodeLit211 = true := by
  decide +kernel

/-- The packed pairings at the node `212`. -/
def nodeLit212 : ℕ := precomputed% 26775 0xa8262596d9301719
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 212)
    (fun v ↦ residualKernel.profStage1 v 212) 212)

/-- The check of the node `212`. -/
theorem nodeLit212_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 212)
      (fun v ↦ residualKernel.profStage1 v 212) 212 nodeLit212 = true := by
  decide +kernel

/-- The packed pairings at the node `213`. -/
def nodeLit213 : ℕ := precomputed% 26775 0xe85e68867f50f200
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 213)
    (fun v ↦ residualKernel.profStage1 v 213) 213)

/-- The check of the node `213`. -/
theorem nodeLit213_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 213)
      (fun v ↦ residualKernel.profStage1 v 213) 213 nodeLit213 = true := by
  decide +kernel

/-- The packed pairings at the node `214`. -/
def nodeLit214 : ℕ := precomputed% 26775 0x0e2390d1d0db556c
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 214)
    (fun v ↦ residualKernel.profStage1 v 214) 214)

/-- The check of the node `214`. -/
theorem nodeLit214_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 214)
      (fun v ↦ residualKernel.profStage1 v 214) 214 nodeLit214 = true := by
  decide +kernel

/-- The packed pairings at the node `215`. -/
def nodeLit215 : ℕ := precomputed% 26775 0xd1bc12442e441783
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 215)
    (fun v ↦ residualKernel.profStage1 v 215) 215)

/-- The check of the node `215`. -/
theorem nodeLit215_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 215)
      (fun v ↦ residualKernel.profStage1 v 215) 215 nodeLit215 = true := by
  decide +kernel

/-- The packed pairings at the node `216`. -/
def nodeLit216 : ℕ := precomputed% 26775 0x7a3ff0e579e54bbf
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 216)
    (fun v ↦ residualKernel.profStage1 v 216) 216)

/-- The check of the node `216`. -/
theorem nodeLit216_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 216)
      (fun v ↦ residualKernel.profStage1 v 216) 216 nodeLit216 = true := by
  decide +kernel

/-- The packed pairings at the node `217`. -/
def nodeLit217 : ℕ := precomputed% 26775 0x308369c9c850ab42
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 217)
    (fun v ↦ residualKernel.profStage1 v 217) 217)

/-- The check of the node `217`. -/
theorem nodeLit217_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 217)
      (fun v ↦ residualKernel.profStage1 v 217) 217 nodeLit217 = true := by
  decide +kernel

/-- The packed pairings at the node `218`. -/
def nodeLit218 : ℕ := precomputed% 26775 0x6eb845db7b27c3ed
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 218)
    (fun v ↦ residualKernel.profStage1 v 218) 218)

/-- The check of the node `218`. -/
theorem nodeLit218_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 218)
      (fun v ↦ residualKernel.profStage1 v 218) 218 nodeLit218 = true := by
  decide +kernel

/-- The packed pairings at the node `219`. -/
def nodeLit219 : ℕ := precomputed% 26775 0xb705a74ec10f1a54
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 219)
    (fun v ↦ residualKernel.profStage1 v 219) 219)

/-- The check of the node `219`. -/
theorem nodeLit219_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 219)
      (fun v ↦ residualKernel.profStage1 v 219) 219 nodeLit219 = true := by
  decide +kernel

/-- The packed pairings at the node `220`. -/
def nodeLit220 : ℕ := precomputed% 26775 0xfdab9d56c463d07f
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 220)
    (fun v ↦ residualKernel.profStage1 v 220) 220)

/-- The check of the node `220`. -/
theorem nodeLit220_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 220)
      (fun v ↦ residualKernel.profStage1 v 220) 220 nodeLit220 = true := by
  decide +kernel

/-- The packed pairings at the node `221`. -/
def nodeLit221 : ℕ := precomputed% 26775 0x8c29dbea9694e076
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 221)
    (fun v ↦ residualKernel.profStage1 v 221) 221)

/-- The check of the node `221`. -/
theorem nodeLit221_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 221)
      (fun v ↦ residualKernel.profStage1 v 221) 221 nodeLit221 = true := by
  decide +kernel

/-- The packed pairings at the node `222`. -/
def nodeLit222 : ℕ := precomputed% 26775 0x96176b41ce2d2682
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 222)
    (fun v ↦ residualKernel.profStage1 v 222) 222)

/-- The check of the node `222`. -/
theorem nodeLit222_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 222)
      (fun v ↦ residualKernel.profStage1 v 222) 222 nodeLit222 = true := by
  decide +kernel

/-- The packed pairings at the node `223`. -/
def nodeLit223 : ℕ := precomputed% 26775 0x2e063776c77f7938
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 223)
    (fun v ↦ residualKernel.profStage1 v 223) 223)

/-- The check of the node `223`. -/
theorem nodeLit223_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 223)
      (fun v ↦ residualKernel.profStage1 v 223) 223 nodeLit223 = true := by
  decide +kernel

/-- The packed pairings at the node `224`. -/
def nodeLit224 : ℕ := precomputed% 26775 0xa646f2b8fd3b187f
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 224)
    (fun v ↦ residualKernel.profStage1 v 224) 224)

/-- The check of the node `224`. -/
theorem nodeLit224_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 224)
      (fun v ↦ residualKernel.profStage1 v 224) 224 nodeLit224 = true := by
  decide +kernel

/-- The packed pairings at the node `225`. -/
def nodeLit225 : ℕ := precomputed% 26775 0x2d806f06aeb51703
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 225)
    (fun v ↦ residualKernel.profStage1 v 225) 225)

/-- The check of the node `225`. -/
theorem nodeLit225_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 225)
      (fun v ↦ residualKernel.profStage1 v 225) 225 nodeLit225 = true := by
  decide +kernel

/-- The packed pairings at the node `226`. -/
def nodeLit226 : ℕ := precomputed% 26775 0xd15e353309c95887
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 226)
    (fun v ↦ residualKernel.profStage1 v 226) 226)

/-- The check of the node `226`. -/
theorem nodeLit226_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 226)
      (fun v ↦ residualKernel.profStage1 v 226) 226 nodeLit226 = true := by
  decide +kernel

/-- The packed pairings at the node `227`. -/
def nodeLit227 : ℕ := precomputed% 26775 0xa445da4e972b3ba2
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 227)
    (fun v ↦ residualKernel.profStage1 v 227) 227)

/-- The check of the node `227`. -/
theorem nodeLit227_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 227)
      (fun v ↦ residualKernel.profStage1 v 227) 227 nodeLit227 = true := by
  decide +kernel

/-- The packed pairings at the node `228`. -/
def nodeLit228 : ℕ := precomputed% 26775 0x84d2e8b697fdb141
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 228)
    (fun v ↦ residualKernel.profStage1 v 228) 228)

/-- The check of the node `228`. -/
theorem nodeLit228_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 228)
      (fun v ↦ residualKernel.profStage1 v 228) 228 nodeLit228 = true := by
  decide +kernel

/-- The packed pairings at the node `229`. -/
def nodeLit229 : ℕ := precomputed% 26775 0x55cdc8ad9ce42e82
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 229)
    (fun v ↦ residualKernel.profStage1 v 229) 229)

/-- The check of the node `229`. -/
theorem nodeLit229_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 229)
      (fun v ↦ residualKernel.profStage1 v 229) 229 nodeLit229 = true := by
  decide +kernel

/-- The packed pairings at the node `230`. -/
def nodeLit230 : ℕ := precomputed% 26775 0xfba66d6fe01b6c33
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 230)
    (fun v ↦ residualKernel.profStage1 v 230) 230)

/-- The check of the node `230`. -/
theorem nodeLit230_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 230)
      (fun v ↦ residualKernel.profStage1 v 230) 230 nodeLit230 = true := by
  decide +kernel

/-- The packed pairings at the node `231`. -/
def nodeLit231 : ℕ := precomputed% 26775 0x5eb735642f68904d
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 231)
    (fun v ↦ residualKernel.profStage1 v 231) 231)

/-- The check of the node `231`. -/
theorem nodeLit231_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 231)
      (fun v ↦ residualKernel.profStage1 v 231) 231 nodeLit231 = true := by
  decide +kernel

/-- The packed pairings at the node `232`. -/
def nodeLit232 : ℕ := precomputed% 26775 0x4fd9c110d94340de
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 232)
    (fun v ↦ residualKernel.profStage1 v 232) 232)

/-- The check of the node `232`. -/
theorem nodeLit232_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 232)
      (fun v ↦ residualKernel.profStage1 v 232) 232 nodeLit232 = true := by
  decide +kernel

/-- The packed pairings at the node `233`. -/
def nodeLit233 : ℕ := precomputed% 26775 0xf2d15a79e52aee64
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 233)
    (fun v ↦ residualKernel.profStage1 v 233) 233)

/-- The check of the node `233`. -/
theorem nodeLit233_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 233)
      (fun v ↦ residualKernel.profStage1 v 233) 233 nodeLit233 = true := by
  decide +kernel

/-- The packed pairings at the node `234`. -/
def nodeLit234 : ℕ := precomputed% 26775 0x000f83d9ad3d9f6b
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 234)
    (fun v ↦ residualKernel.profStage1 v 234) 234)

/-- The check of the node `234`. -/
theorem nodeLit234_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 234)
      (fun v ↦ residualKernel.profStage1 v 234) 234 nodeLit234 = true := by
  decide +kernel

/-- The packed pairings at the node `235`. -/
def nodeLit235 : ℕ := precomputed% 26775 0x570df67c7c3fe1be
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 235)
    (fun v ↦ residualKernel.profStage1 v 235) 235)

/-- The check of the node `235`. -/
theorem nodeLit235_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 235)
      (fun v ↦ residualKernel.profStage1 v 235) 235 nodeLit235 = true := by
  decide +kernel

/-- The packed pairings at the node `236`. -/
def nodeLit236 : ℕ := precomputed% 26775 0x274a067020da043a
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 236)
    (fun v ↦ residualKernel.profStage1 v 236) 236)

/-- The check of the node `236`. -/
theorem nodeLit236_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 236)
      (fun v ↦ residualKernel.profStage1 v 236) 236 nodeLit236 = true := by
  decide +kernel

/-- The packed pairings at the node `237`. -/
def nodeLit237 : ℕ := precomputed% 26775 0x11398ac385a0020d
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 237)
    (fun v ↦ residualKernel.profStage1 v 237) 237)

/-- The check of the node `237`. -/
theorem nodeLit237_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 237)
      (fun v ↦ residualKernel.profStage1 v 237) 237 nodeLit237 = true := by
  decide +kernel

/-- The packed pairings at the node `238`. -/
def nodeLit238 : ℕ := precomputed% 26775 0x6429f31a7845cb36
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 238)
    (fun v ↦ residualKernel.profStage1 v 238) 238)

/-- The check of the node `238`. -/
theorem nodeLit238_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 238)
      (fun v ↦ residualKernel.profStage1 v 238) 238 nodeLit238 = true := by
  decide +kernel

/-- The packed pairings at the node `239`. -/
def nodeLit239 : ℕ := precomputed% 26775 0x3d5bf9b6c9db1a8e
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 239)
    (fun v ↦ residualKernel.profStage1 v 239) 239)

/-- The check of the node `239`. -/
theorem nodeLit239_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 239)
      (fun v ↦ residualKernel.profStage1 v 239) 239 nodeLit239 = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.Shifted.Lower
