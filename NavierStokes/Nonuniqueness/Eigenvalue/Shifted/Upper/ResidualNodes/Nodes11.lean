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
# The residual pairings of the upper family at the nodes 165 to 179

For every node `j` of this range, `nodeLit165` to `nodeLit179` store the packed pairings of the 25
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

/-- The packed pairings at the node `165`. -/
def nodeLit165 : ℕ := precomputed% 26775 0xa1f48207b9146145
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 165)
    (fun v ↦ residualKernel.profStage1 v 165) 165)

/-- The check of the node `165`. -/
theorem nodeLit165_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 165)
      (fun v ↦ residualKernel.profStage1 v 165) 165 nodeLit165 = true := by
  decide +kernel

/-- The packed pairings at the node `166`. -/
def nodeLit166 : ℕ := precomputed% 26775 0x0d1f94dc66a9add7
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 166)
    (fun v ↦ residualKernel.profStage1 v 166) 166)

/-- The check of the node `166`. -/
theorem nodeLit166_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 166)
      (fun v ↦ residualKernel.profStage1 v 166) 166 nodeLit166 = true := by
  decide +kernel

/-- The packed pairings at the node `167`. -/
def nodeLit167 : ℕ := precomputed% 26775 0x1f1b07c8a57019df
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 167)
    (fun v ↦ residualKernel.profStage1 v 167) 167)

/-- The check of the node `167`. -/
theorem nodeLit167_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 167)
      (fun v ↦ residualKernel.profStage1 v 167) 167 nodeLit167 = true := by
  decide +kernel

/-- The packed pairings at the node `168`. -/
def nodeLit168 : ℕ := precomputed% 26775 0x16ab30aae6973fec
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 168)
    (fun v ↦ residualKernel.profStage1 v 168) 168)

/-- The check of the node `168`. -/
theorem nodeLit168_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 168)
      (fun v ↦ residualKernel.profStage1 v 168) 168 nodeLit168 = true := by
  decide +kernel

/-- The packed pairings at the node `169`. -/
def nodeLit169 : ℕ := precomputed% 26775 0x175e46d497599711
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 169)
    (fun v ↦ residualKernel.profStage1 v 169) 169)

/-- The check of the node `169`. -/
theorem nodeLit169_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 169)
      (fun v ↦ residualKernel.profStage1 v 169) 169 nodeLit169 = true := by
  decide +kernel

/-- The packed pairings at the node `170`. -/
def nodeLit170 : ℕ := precomputed% 26775 0x4e9978390dfb30fb
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 170)
    (fun v ↦ residualKernel.profStage1 v 170) 170)

/-- The check of the node `170`. -/
theorem nodeLit170_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 170)
      (fun v ↦ residualKernel.profStage1 v 170) 170 nodeLit170 = true := by
  decide +kernel

/-- The packed pairings at the node `171`. -/
def nodeLit171 : ℕ := precomputed% 26775 0xda82e4f6d0493f12
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 171)
    (fun v ↦ residualKernel.profStage1 v 171) 171)

/-- The check of the node `171`. -/
theorem nodeLit171_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 171)
      (fun v ↦ residualKernel.profStage1 v 171) 171 nodeLit171 = true := by
  decide +kernel

/-- The packed pairings at the node `172`. -/
def nodeLit172 : ℕ := precomputed% 26775 0x6fff51a9e83601d1
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 172)
    (fun v ↦ residualKernel.profStage1 v 172) 172)

/-- The check of the node `172`. -/
theorem nodeLit172_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 172)
      (fun v ↦ residualKernel.profStage1 v 172) 172 nodeLit172 = true := by
  decide +kernel

/-- The packed pairings at the node `173`. -/
def nodeLit173 : ℕ := precomputed% 26775 0x497f653439460f8a
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 173)
    (fun v ↦ residualKernel.profStage1 v 173) 173)

/-- The check of the node `173`. -/
theorem nodeLit173_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 173)
      (fun v ↦ residualKernel.profStage1 v 173) 173 nodeLit173 = true := by
  decide +kernel

/-- The packed pairings at the node `174`. -/
def nodeLit174 : ℕ := precomputed% 26775 0x57e59c4557a88544
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 174)
    (fun v ↦ residualKernel.profStage1 v 174) 174)

/-- The check of the node `174`. -/
theorem nodeLit174_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 174)
      (fun v ↦ residualKernel.profStage1 v 174) 174 nodeLit174 = true := by
  decide +kernel

/-- The packed pairings at the node `175`. -/
def nodeLit175 : ℕ := precomputed% 26775 0x9834ef7370aad29d
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 175)
    (fun v ↦ residualKernel.profStage1 v 175) 175)

/-- The check of the node `175`. -/
theorem nodeLit175_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 175)
      (fun v ↦ residualKernel.profStage1 v 175) 175 nodeLit175 = true := by
  decide +kernel

/-- The packed pairings at the node `176`. -/
def nodeLit176 : ℕ := precomputed% 26775 0xc9bc760fd1c7b208
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 176)
    (fun v ↦ residualKernel.profStage1 v 176) 176)

/-- The check of the node `176`. -/
theorem nodeLit176_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 176)
      (fun v ↦ residualKernel.profStage1 v 176) 176 nodeLit176 = true := by
  decide +kernel

/-- The packed pairings at the node `177`. -/
def nodeLit177 : ℕ := precomputed% 26775 0xbbd08e9fa0501e98
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 177)
    (fun v ↦ residualKernel.profStage1 v 177) 177)

/-- The check of the node `177`. -/
theorem nodeLit177_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 177)
      (fun v ↦ residualKernel.profStage1 v 177) 177 nodeLit177 = true := by
  decide +kernel

/-- The packed pairings at the node `178`. -/
def nodeLit178 : ℕ := precomputed% 26775 0x4bcdd4e2300d0604
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 178)
    (fun v ↦ residualKernel.profStage1 v 178) 178)

/-- The check of the node `178`. -/
theorem nodeLit178_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 178)
      (fun v ↦ residualKernel.profStage1 v 178) 178 nodeLit178 = true := by
  decide +kernel

/-- The packed pairings at the node `179`. -/
def nodeLit179 : ℕ := precomputed% 26775 0xb2725c01e3b511fb
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 179)
    (fun v ↦ residualKernel.profStage1 v 179) 179)

/-- The check of the node `179`. -/
theorem nodeLit179_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 179)
      (fun v ↦ residualKernel.profStage1 v 179) 179 nodeLit179 = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.Shifted.Upper
