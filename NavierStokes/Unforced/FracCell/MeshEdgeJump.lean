/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import Mathlib
public import NavierStokes.Unforced.FracCell.StMesh
public import PDE.Analysis.Scalar.Discrete

/-!
# The gauge values on the two sides of a cell differ by the gauge jump of the cell

## Motivation

The pressure of a field is fixed only up to a constant, so each cell shifts its pressure data
by two gauge values, one for its left side and one for its right side. In a mesh these values
are defined along a tree of cells. This module proves the clause `edge_jump` that the bound
for one cell asks of them. It serves the analogue with fractional dissipation
(question `unforced`), and the cell layer of the unforced chain reaches it too.

## The idea

The two sides of every cell belong to classes of nodes. The value of a class is the value at
its root plus the signed sum of the gauge jumps of the cells on a path from the root
(`MeshData.classValue`). The field `path_edges` of `IsMeshData` says: if a cell `K` has a gauge
edge, then the classes of its two sides have the same root, and the path of one of them is the
path of the other followed by `K`, with the sign that fits the side. The two sums then differ
by one term, the gauge jump of `K`.

## Main results

* **all** `Breakdown.CellCert.CellCoordinates.meshEdgeJump`: `MeshEdgeJumpStatement` holds: for
  `1 < α < 5/4`, form data `c` and mesh data with `IsMeshData`, for every cell `K` whose gauge
  specification has an edge and every admissible `x`,
  `M.canonicalRight K x = M.canonicalLeft K x + gaugeJump` of the layout of `K` at `x`.

There are 2 further lemmas: two classes with the same root, the same root side and the same
root datum have the same root value.

## Relations

`Breakdown.CellCert.CellCoordinates.MeshEdgeJumpStatement` is defined in
`NavierStokes.Unforced.FracCell.StMesh`. The result is used by
`NavierStokes.Unforced.FracCell.MeshSkeletonPair`,
`NavierStokes.Unforced.FracCell.CellAnalysisAssembly` and
`NavierStokes.Unforced.FracCell.FinalChain`, where it gives the field `edge_jump` of
`Breakdown.CellCert.CellCoordinates.IsCellCoords`.

## What stays open

`IsMeshData` is a hypothesis; a cell system supplies it. The proof uses its field
`path_edges` only.
-/

open PDE.Analysis

@[expose] public section

noncomputable section

namespace Breakdown

namespace CellCert

namespace CellCoordinates

open SteadyCert Assembly CellAnalysis CellFormula

namespace MeshEdgeJumpInternal

theorem rootValue_congr {k N : ℕ} {Sp : CellSplit k N} (M : MeshData k N Sp) (x : FieldTuple k)
    {a b : Fin M.classCount} (h1 : M.classRoot a = M.classRoot b) (h2 : M.classRootSide a = M.classRootSide b)
    (h3 : HEq (M.classRootDatum a) (M.classRootDatum b)) : M.rootValue x a = M.rootValue x b := by
  unfold MeshData.rootValue
  rw [h2]
  exact congr_of_eq_of_heq (β := fun K => Fin (M.coords K).layout.presCount × Fin (M.coords K).layout.degSide)
    (fun K d => -((M.coords K).layout.pressureDatumValue x d) /
      (if M.classRootSide b then (M.coords K).layout.shiftCoefRight d else (M.coords K).layout.shiftCoefLeft d))
    h1 h3

end MeshEdgeJumpInternal

open MeshEdgeJumpInternal

theorem meshEdgeJump : MeshEdgeJumpStatement := by
  intro α _ _ k N c _ Sp M hM K e he x _
  obtain ⟨⟨h1, h2, h3⟩, hp⟩ := hM.path_edges K e he
  have hr := rootValue_congr M x h1 h2 h3
  unfold MeshData.canonicalRight MeshData.canonicalLeft MeshData.classValue
  rcases hp with hp | hp
  · rw [hp, hr, List.map_append, List.sum_append]
    simp only [List.map_cons, List.map_nil, ite_true, List.sum_cons, List.sum_nil]
    ring
  · rw [hp, hr, List.map_append, List.sum_append]
    simp only [List.map_cons, List.map_nil, Bool.false_eq_true, ite_false, List.sum_cons, List.sum_nil]
    ring

end CellCoordinates

end CellCert

end Breakdown
