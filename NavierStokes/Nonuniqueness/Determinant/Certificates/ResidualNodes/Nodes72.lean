/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.Determinant.ResidualInstance
public import CAS.Numerics.NatLiteral
public import NavierStokes.Nonuniqueness.Precomputed

-- Compiled producers for precomputed% verify/write; read mode checks the source term.
meta import NavierStokes.Nonuniqueness.Precomputed -- shake: keep
meta import NavierStokes.Nonuniqueness.Determinant.ResidualInstance -- shake: keep

/-!
# The residual pairings at the nodes 1800 to 1806

For every node `j` of this range, `resNode j` stores the packed pairings of the 25 stored odd fields
at `β = jπ/3612` (computed beforehand by the compiled code of `nodePack` and read from its data file
by `precomputed%`), and the kernel checks `nodeCheck` with it: the bounds of the node constants, the
guards of the series and of the rounded residual rows, and the packed pairings equal to the stored
value. Written by `Computation/Determinant/residual-kernel-modules.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Determinant

/-- The packed pairings at the node `1800`. -/
def resNode1800 : ℕ := precomputed% 26775 0xef402b0f2a141a6f
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1800)
    (fun v ↦ residualKernel.profStage1 v 1800) 1800)

/-- At `β = 1800π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1800`. -/
theorem resNode1800_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1800)
      (fun v ↦ residualKernel.profStage1 v 1800) 1800 resNode1800 = true := by
  decide +kernel

/-- The packed pairings at the node `1801`. -/
def resNode1801 : ℕ := precomputed% 26775 0xe10563529bc523da
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1801)
    (fun v ↦ residualKernel.profStage1 v 1801) 1801)

/-- At `β = 1801π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1801`. -/
theorem resNode1801_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1801)
      (fun v ↦ residualKernel.profStage1 v 1801) 1801 resNode1801 = true := by
  decide +kernel

/-- The packed pairings at the node `1802`. -/
def resNode1802 : ℕ := precomputed% 26775 0xc14d56e78f856223
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1802)
    (fun v ↦ residualKernel.profStage1 v 1802) 1802)

/-- At `β = 1802π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1802`. -/
theorem resNode1802_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1802)
      (fun v ↦ residualKernel.profStage1 v 1802) 1802 resNode1802 = true := by
  decide +kernel

/-- The packed pairings at the node `1803`. -/
def resNode1803 : ℕ := precomputed% 26775 0xa4d1e4221a715750
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1803)
    (fun v ↦ residualKernel.profStage1 v 1803) 1803)

/-- At `β = 1803π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1803`. -/
theorem resNode1803_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1803)
      (fun v ↦ residualKernel.profStage1 v 1803) 1803 resNode1803 = true := by
  decide +kernel

/-- The packed pairings at the node `1804`. -/
def resNode1804 : ℕ := precomputed% 26775 0xfef3406f76a5ee8a
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1804)
    (fun v ↦ residualKernel.profStage1 v 1804) 1804)

/-- At `β = 1804π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1804`. -/
theorem resNode1804_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1804)
      (fun v ↦ residualKernel.profStage1 v 1804) 1804 resNode1804 = true := by
  decide +kernel

/-- The packed pairings at the node `1805`. -/
def resNode1805 : ℕ := precomputed% 26775 0x7541ce3205d212de
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1805)
    (fun v ↦ residualKernel.profStage1 v 1805) 1805)

/-- At `β = 1805π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1805`. -/
theorem resNode1805_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1805)
      (fun v ↦ residualKernel.profStage1 v 1805) 1805 resNode1805 = true := by
  decide +kernel

/-- The packed pairings at the node `1806`. -/
def resNode1806 : ℕ := precomputed% 26775 0xae40a6dff1a1f137
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1806)
    (fun v ↦ residualKernel.profStage1 v 1806) 1806)

/-- At `β = 1806π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1806`. -/
theorem resNode1806_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1806)
      (fun v ↦ residualKernel.profStage1 v 1806) 1806 resNode1806 = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.Determinant
