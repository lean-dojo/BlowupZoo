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
# The residual pairings of the upper family at the nodes 1500 to 1514

For every node `j` of this range, `nodeLit1500` to `nodeLit1514` store the packed pairings of the 25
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

/-- The packed pairings at the node `1500`. -/
def nodeLit1500 : ℕ := precomputed% 26775 0xc51da4d39fe83f66
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1500)
    (fun v ↦ residualKernel.profStage1 v 1500) 1500)

/-- The check of the node `1500`. -/
theorem nodeLit1500_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1500)
      (fun v ↦ residualKernel.profStage1 v 1500) 1500 nodeLit1500 = true := by
  decide +kernel

/-- The packed pairings at the node `1501`. -/
def nodeLit1501 : ℕ := precomputed% 26775 0xfe5039c02b25dfe8
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1501)
    (fun v ↦ residualKernel.profStage1 v 1501) 1501)

/-- The check of the node `1501`. -/
theorem nodeLit1501_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1501)
      (fun v ↦ residualKernel.profStage1 v 1501) 1501 nodeLit1501 = true := by
  decide +kernel

/-- The packed pairings at the node `1502`. -/
def nodeLit1502 : ℕ := precomputed% 26775 0x0c992b6498a579bc
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1502)
    (fun v ↦ residualKernel.profStage1 v 1502) 1502)

/-- The check of the node `1502`. -/
theorem nodeLit1502_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1502)
      (fun v ↦ residualKernel.profStage1 v 1502) 1502 nodeLit1502 = true := by
  decide +kernel

/-- The packed pairings at the node `1503`. -/
def nodeLit1503 : ℕ := precomputed% 26775 0x2c44dcea3f35fea5
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1503)
    (fun v ↦ residualKernel.profStage1 v 1503) 1503)

/-- The check of the node `1503`. -/
theorem nodeLit1503_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1503)
      (fun v ↦ residualKernel.profStage1 v 1503) 1503 nodeLit1503 = true := by
  decide +kernel

/-- The packed pairings at the node `1504`. -/
def nodeLit1504 : ℕ := precomputed% 26775 0xa7e6298774715727
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1504)
    (fun v ↦ residualKernel.profStage1 v 1504) 1504)

/-- The check of the node `1504`. -/
theorem nodeLit1504_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1504)
      (fun v ↦ residualKernel.profStage1 v 1504) 1504 nodeLit1504 = true := by
  decide +kernel

/-- The packed pairings at the node `1505`. -/
def nodeLit1505 : ℕ := precomputed% 26775 0x88f9f10c9db405e3
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1505)
    (fun v ↦ residualKernel.profStage1 v 1505) 1505)

/-- The check of the node `1505`. -/
theorem nodeLit1505_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1505)
      (fun v ↦ residualKernel.profStage1 v 1505) 1505 nodeLit1505 = true := by
  decide +kernel

/-- The packed pairings at the node `1506`. -/
def nodeLit1506 : ℕ := precomputed% 26775 0x59b1d648ae948876
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1506)
    (fun v ↦ residualKernel.profStage1 v 1506) 1506)

/-- The check of the node `1506`. -/
theorem nodeLit1506_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1506)
      (fun v ↦ residualKernel.profStage1 v 1506) 1506 nodeLit1506 = true := by
  decide +kernel

/-- The packed pairings at the node `1507`. -/
def nodeLit1507 : ℕ := precomputed% 26775 0xc3ea7308901dea2a
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1507)
    (fun v ↦ residualKernel.profStage1 v 1507) 1507)

/-- The check of the node `1507`. -/
theorem nodeLit1507_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1507)
      (fun v ↦ residualKernel.profStage1 v 1507) 1507 nodeLit1507 = true := by
  decide +kernel

/-- The packed pairings at the node `1508`. -/
def nodeLit1508 : ℕ := precomputed% 26775 0x21a9b0717b94f00f
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1508)
    (fun v ↦ residualKernel.profStage1 v 1508) 1508)

/-- The check of the node `1508`. -/
theorem nodeLit1508_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1508)
      (fun v ↦ residualKernel.profStage1 v 1508) 1508 nodeLit1508 = true := by
  decide +kernel

/-- The packed pairings at the node `1509`. -/
def nodeLit1509 : ℕ := precomputed% 26775 0x2444a1df71bde61b
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1509)
    (fun v ↦ residualKernel.profStage1 v 1509) 1509)

/-- The check of the node `1509`. -/
theorem nodeLit1509_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1509)
      (fun v ↦ residualKernel.profStage1 v 1509) 1509 nodeLit1509 = true := by
  decide +kernel

/-- The packed pairings at the node `1510`. -/
def nodeLit1510 : ℕ := precomputed% 26775 0x16a624d627f8c1d1
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1510)
    (fun v ↦ residualKernel.profStage1 v 1510) 1510)

/-- The check of the node `1510`. -/
theorem nodeLit1510_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1510)
      (fun v ↦ residualKernel.profStage1 v 1510) 1510 nodeLit1510 = true := by
  decide +kernel

/-- The packed pairings at the node `1511`. -/
def nodeLit1511 : ℕ := precomputed% 26775 0x4738ae7c40ca9885
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1511)
    (fun v ↦ residualKernel.profStage1 v 1511) 1511)

/-- The check of the node `1511`. -/
theorem nodeLit1511_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1511)
      (fun v ↦ residualKernel.profStage1 v 1511) 1511 nodeLit1511 = true := by
  decide +kernel

/-- The packed pairings at the node `1512`. -/
def nodeLit1512 : ℕ := precomputed% 26775 0x1778695933a1b918
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1512)
    (fun v ↦ residualKernel.profStage1 v 1512) 1512)

/-- The check of the node `1512`. -/
theorem nodeLit1512_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1512)
      (fun v ↦ residualKernel.profStage1 v 1512) 1512 nodeLit1512 = true := by
  decide +kernel

/-- The packed pairings at the node `1513`. -/
def nodeLit1513 : ℕ := precomputed% 26775 0xc55fd1868cd9e0da
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1513)
    (fun v ↦ residualKernel.profStage1 v 1513) 1513)

/-- The check of the node `1513`. -/
theorem nodeLit1513_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1513)
      (fun v ↦ residualKernel.profStage1 v 1513) 1513 nodeLit1513 = true := by
  decide +kernel

/-- The packed pairings at the node `1514`. -/
def nodeLit1514 : ℕ := precomputed% 26775 0x6d6995e6e6508aa2
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1514)
    (fun v ↦ residualKernel.profStage1 v 1514) 1514)

/-- The check of the node `1514`. -/
theorem nodeLit1514_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1514)
      (fun v ↦ residualKernel.profStage1 v 1514) 1514 nodeLit1514 = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.Shifted.Upper
