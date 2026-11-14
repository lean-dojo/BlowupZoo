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
# The residual pairings of the lower family at the nodes 1695 to 1709

For every node `j` of this range, `nodeLit1695` to `nodeLit1709` store the packed pairings of the 25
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

/-- The packed pairings at the node `1695`. -/
def nodeLit1695 : ℕ := precomputed% 26775 0x11d32cd52f643500
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1695)
    (fun v ↦ residualKernel.profStage1 v 1695) 1695)

/-- The check of the node `1695`. -/
theorem nodeLit1695_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1695)
      (fun v ↦ residualKernel.profStage1 v 1695) 1695 nodeLit1695 = true := by
  decide +kernel

/-- The packed pairings at the node `1696`. -/
def nodeLit1696 : ℕ := precomputed% 26775 0xec454688a285586c
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1696)
    (fun v ↦ residualKernel.profStage1 v 1696) 1696)

/-- The check of the node `1696`. -/
theorem nodeLit1696_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1696)
      (fun v ↦ residualKernel.profStage1 v 1696) 1696 nodeLit1696 = true := by
  decide +kernel

/-- The packed pairings at the node `1697`. -/
def nodeLit1697 : ℕ := precomputed% 26775 0x40145d0772d08388
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1697)
    (fun v ↦ residualKernel.profStage1 v 1697) 1697)

/-- The check of the node `1697`. -/
theorem nodeLit1697_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1697)
      (fun v ↦ residualKernel.profStage1 v 1697) 1697 nodeLit1697 = true := by
  decide +kernel

/-- The packed pairings at the node `1698`. -/
def nodeLit1698 : ℕ := precomputed% 26775 0xa5ea919191ac40d2
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1698)
    (fun v ↦ residualKernel.profStage1 v 1698) 1698)

/-- The check of the node `1698`. -/
theorem nodeLit1698_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1698)
      (fun v ↦ residualKernel.profStage1 v 1698) 1698 nodeLit1698 = true := by
  decide +kernel

/-- The packed pairings at the node `1699`. -/
def nodeLit1699 : ℕ := precomputed% 26775 0xad7ad8d919c56f4b
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1699)
    (fun v ↦ residualKernel.profStage1 v 1699) 1699)

/-- The check of the node `1699`. -/
theorem nodeLit1699_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1699)
      (fun v ↦ residualKernel.profStage1 v 1699) 1699 nodeLit1699 = true := by
  decide +kernel

/-- The packed pairings at the node `1700`. -/
def nodeLit1700 : ℕ := precomputed% 26775 0xb37083de93879470
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1700)
    (fun v ↦ residualKernel.profStage1 v 1700) 1700)

/-- The check of the node `1700`. -/
theorem nodeLit1700_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1700)
      (fun v ↦ residualKernel.profStage1 v 1700) 1700 nodeLit1700 = true := by
  decide +kernel

/-- The packed pairings at the node `1701`. -/
def nodeLit1701 : ℕ := precomputed% 26775 0xefafdc7c7d7c779d
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1701)
    (fun v ↦ residualKernel.profStage1 v 1701) 1701)

/-- The check of the node `1701`. -/
theorem nodeLit1701_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1701)
      (fun v ↦ residualKernel.profStage1 v 1701) 1701 nodeLit1701 = true := by
  decide +kernel

/-- The packed pairings at the node `1702`. -/
def nodeLit1702 : ℕ := precomputed% 26775 0xfaaaa2d1b24f1a5c
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1702)
    (fun v ↦ residualKernel.profStage1 v 1702) 1702)

/-- The check of the node `1702`. -/
theorem nodeLit1702_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1702)
      (fun v ↦ residualKernel.profStage1 v 1702) 1702 nodeLit1702 = true := by
  decide +kernel

/-- The packed pairings at the node `1703`. -/
def nodeLit1703 : ℕ := precomputed% 26775 0x5bd860ca745f1943
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1703)
    (fun v ↦ residualKernel.profStage1 v 1703) 1703)

/-- The check of the node `1703`. -/
theorem nodeLit1703_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1703)
      (fun v ↦ residualKernel.profStage1 v 1703) 1703 nodeLit1703 = true := by
  decide +kernel

/-- The packed pairings at the node `1704`. -/
def nodeLit1704 : ℕ := precomputed% 26775 0xd6c48c06e7304365
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1704)
    (fun v ↦ residualKernel.profStage1 v 1704) 1704)

/-- The check of the node `1704`. -/
theorem nodeLit1704_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1704)
      (fun v ↦ residualKernel.profStage1 v 1704) 1704 nodeLit1704 = true := by
  decide +kernel

/-- The packed pairings at the node `1705`. -/
def nodeLit1705 : ℕ := precomputed% 26775 0x518699b2f6994e07
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1705)
    (fun v ↦ residualKernel.profStage1 v 1705) 1705)

/-- The check of the node `1705`. -/
theorem nodeLit1705_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1705)
      (fun v ↦ residualKernel.profStage1 v 1705) 1705 nodeLit1705 = true := by
  decide +kernel

/-- The packed pairings at the node `1706`. -/
def nodeLit1706 : ℕ := precomputed% 26775 0xf3a3497bbc4c86b4
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1706)
    (fun v ↦ residualKernel.profStage1 v 1706) 1706)

/-- The check of the node `1706`. -/
theorem nodeLit1706_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1706)
      (fun v ↦ residualKernel.profStage1 v 1706) 1706 nodeLit1706 = true := by
  decide +kernel

/-- The packed pairings at the node `1707`. -/
def nodeLit1707 : ℕ := precomputed% 26775 0x3f55793522d23f93
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1707)
    (fun v ↦ residualKernel.profStage1 v 1707) 1707)

/-- The check of the node `1707`. -/
theorem nodeLit1707_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1707)
      (fun v ↦ residualKernel.profStage1 v 1707) 1707 nodeLit1707 = true := by
  decide +kernel

/-- The packed pairings at the node `1708`. -/
def nodeLit1708 : ℕ := precomputed% 26775 0xa7f9b1e0bcf29969
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1708)
    (fun v ↦ residualKernel.profStage1 v 1708) 1708)

/-- The check of the node `1708`. -/
theorem nodeLit1708_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1708)
      (fun v ↦ residualKernel.profStage1 v 1708) 1708 nodeLit1708 = true := by
  decide +kernel

/-- The packed pairings at the node `1709`. -/
def nodeLit1709 : ℕ := precomputed% 26775 0xb1172334692a22ef
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1709)
    (fun v ↦ residualKernel.profStage1 v 1709) 1709)

/-- The check of the node `1709`. -/
theorem nodeLit1709_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1709)
      (fun v ↦ residualKernel.profStage1 v 1709) 1709 nodeLit1709 = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.Shifted.Lower
