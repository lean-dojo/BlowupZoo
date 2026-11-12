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
# The residual pairings of the lower family at the nodes 225 to 239

For every node `j` of this range, `nodeLit225` to `nodeLit239` store the packed pairings of the 25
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
