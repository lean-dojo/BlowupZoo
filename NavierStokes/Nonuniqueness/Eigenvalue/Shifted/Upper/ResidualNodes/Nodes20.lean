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
# The residual pairings of the upper family at the nodes 300 to 314

For every node `j` of this range, `nodeLit300` to `nodeLit314` store the packed pairings of the 25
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

/-- The packed pairings at the node `300`. -/
def nodeLit300 : ℕ := precomputed% 26775 0x4c579acb28a9d786
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 300)
    (fun v ↦ residualKernel.profStage1 v 300) 300)

/-- The check of the node `300`. -/
theorem nodeLit300_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 300)
      (fun v ↦ residualKernel.profStage1 v 300) 300 nodeLit300 = true := by
  decide +kernel

/-- The packed pairings at the node `301`. -/
def nodeLit301 : ℕ := precomputed% 26775 0x9acd2c69a436dd11
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 301)
    (fun v ↦ residualKernel.profStage1 v 301) 301)

/-- The check of the node `301`. -/
theorem nodeLit301_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 301)
      (fun v ↦ residualKernel.profStage1 v 301) 301 nodeLit301 = true := by
  decide +kernel

/-- The packed pairings at the node `302`. -/
def nodeLit302 : ℕ := precomputed% 26775 0x7115dd51d67f41fe
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 302)
    (fun v ↦ residualKernel.profStage1 v 302) 302)

/-- The check of the node `302`. -/
theorem nodeLit302_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 302)
      (fun v ↦ residualKernel.profStage1 v 302) 302 nodeLit302 = true := by
  decide +kernel

/-- The packed pairings at the node `303`. -/
def nodeLit303 : ℕ := precomputed% 26775 0x16b0703cbbb2c545
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 303)
    (fun v ↦ residualKernel.profStage1 v 303) 303)

/-- The check of the node `303`. -/
theorem nodeLit303_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 303)
      (fun v ↦ residualKernel.profStage1 v 303) 303 nodeLit303 = true := by
  decide +kernel

/-- The packed pairings at the node `304`. -/
def nodeLit304 : ℕ := precomputed% 26775 0x605beb12aeb37358
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 304)
    (fun v ↦ residualKernel.profStage1 v 304) 304)

/-- The check of the node `304`. -/
theorem nodeLit304_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 304)
      (fun v ↦ residualKernel.profStage1 v 304) 304 nodeLit304 = true := by
  decide +kernel

/-- The packed pairings at the node `305`. -/
def nodeLit305 : ℕ := precomputed% 26775 0xde2f4149b4293d57
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 305)
    (fun v ↦ residualKernel.profStage1 v 305) 305)

/-- The check of the node `305`. -/
theorem nodeLit305_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 305)
      (fun v ↦ residualKernel.profStage1 v 305) 305 nodeLit305 = true := by
  decide +kernel

/-- The packed pairings at the node `306`. -/
def nodeLit306 : ℕ := precomputed% 26775 0xbbedd975d0ce3c0f
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 306)
    (fun v ↦ residualKernel.profStage1 v 306) 306)

/-- The check of the node `306`. -/
theorem nodeLit306_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 306)
      (fun v ↦ residualKernel.profStage1 v 306) 306 nodeLit306 = true := by
  decide +kernel

/-- The packed pairings at the node `307`. -/
def nodeLit307 : ℕ := precomputed% 26775 0x8dd83788b85187de
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 307)
    (fun v ↦ residualKernel.profStage1 v 307) 307)

/-- The check of the node `307`. -/
theorem nodeLit307_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 307)
      (fun v ↦ residualKernel.profStage1 v 307) 307 nodeLit307 = true := by
  decide +kernel

/-- The packed pairings at the node `308`. -/
def nodeLit308 : ℕ := precomputed% 26775 0xeee5a1a3bef08e03
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 308)
    (fun v ↦ residualKernel.profStage1 v 308) 308)

/-- The check of the node `308`. -/
theorem nodeLit308_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 308)
      (fun v ↦ residualKernel.profStage1 v 308) 308 nodeLit308 = true := by
  decide +kernel

/-- The packed pairings at the node `309`. -/
def nodeLit309 : ℕ := precomputed% 26775 0x467a37c047e1c3af
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 309)
    (fun v ↦ residualKernel.profStage1 v 309) 309)

/-- The check of the node `309`. -/
theorem nodeLit309_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 309)
      (fun v ↦ residualKernel.profStage1 v 309) 309 nodeLit309 = true := by
  decide +kernel

/-- The packed pairings at the node `310`. -/
def nodeLit310 : ℕ := precomputed% 26775 0xb323ff5b4267118f
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 310)
    (fun v ↦ residualKernel.profStage1 v 310) 310)

/-- The check of the node `310`. -/
theorem nodeLit310_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 310)
      (fun v ↦ residualKernel.profStage1 v 310) 310 nodeLit310 = true := by
  decide +kernel

/-- The packed pairings at the node `311`. -/
def nodeLit311 : ℕ := precomputed% 26775 0x5e178489cf7fe679
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 311)
    (fun v ↦ residualKernel.profStage1 v 311) 311)

/-- The check of the node `311`. -/
theorem nodeLit311_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 311)
      (fun v ↦ residualKernel.profStage1 v 311) 311 nodeLit311 = true := by
  decide +kernel

/-- The packed pairings at the node `312`. -/
def nodeLit312 : ℕ := precomputed% 26775 0x1a0baae25a3215ed
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 312)
    (fun v ↦ residualKernel.profStage1 v 312) 312)

/-- The check of the node `312`. -/
theorem nodeLit312_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 312)
      (fun v ↦ residualKernel.profStage1 v 312) 312 nodeLit312 = true := by
  decide +kernel

/-- The packed pairings at the node `313`. -/
def nodeLit313 : ℕ := precomputed% 26775 0x54d5e097cd5be047
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 313)
    (fun v ↦ residualKernel.profStage1 v 313) 313)

/-- The check of the node `313`. -/
theorem nodeLit313_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 313)
      (fun v ↦ residualKernel.profStage1 v 313) 313 nodeLit313 = true := by
  decide +kernel

/-- The packed pairings at the node `314`. -/
def nodeLit314 : ℕ := precomputed% 26775 0xf6358b4cb75e0123
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 314)
    (fun v ↦ residualKernel.profStage1 v 314) 314)

/-- The check of the node `314`. -/
theorem nodeLit314_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 314)
      (fun v ↦ residualKernel.profStage1 v 314) 314 nodeLit314 = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.Shifted.Upper
