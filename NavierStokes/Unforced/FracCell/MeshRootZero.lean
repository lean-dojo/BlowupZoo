/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.FracCell.StMesh

/-!
# The shifted pressure datum at a root of the gauge is zero

## Motivation

The gauge of a mesh removes the free constant of the pressure: in some cells one pressure
datum, a root, is declared to vanish after the shift by the gauge values. The bound for one
cell uses this (clause `root_zero`). This module proves that the canonical gauge values of
the mesh have the property. It serves the analogue with fractional dissipation
(question `unforced`), and the cell layer of the unforced chain reaches it too.

## The idea

`rootShifted left right x i` is the pressure datum `i` of `x` plus `shiftCoefLeft i` times the
left gauge value plus `shiftCoefRight i` times the right one. By `roots_exact` every root of a
cell is the root datum of a class with an empty path, so the value of the class is its root
value. By `root_cells` the class is the class of the left or of the right side of that cell;
the shift coefficient of that side is not zero, and the other one is zero. The root value is
defined as minus the pressure datum divided by the nonzero coefficient, so the sum is zero.

## Main results

* **all** `Breakdown.CellCert.CellCoordinates.meshRootZero`: `MeshRootZeroStatement` holds: for
  `1 < α < 5/4`, form data `c`, mesh data with `IsMeshData`, every cell `K`, every root `r` of
  its gauge specification and every admissible `x`,
  `rootShifted (M.canonicalLeft K) (M.canonicalRight K) x r = 0` in the layout of `K`.

## Relations

`Breakdown.CellCert.CellCoordinates.MeshRootZeroStatement` is defined in
`NavierStokes.Unforced.FracCell.StMesh` and `Breakdown.CellCert.CellFormula.CellLayout.rootShifted`
in `NavierStokes.Unforced.FracCell.FormulaDataDefs`. The result is used by
`NavierStokes.Unforced.FracCell.MeshSkeletonPair`,
`NavierStokes.Unforced.FracCell.CellAnalysisAssembly` and
`NavierStokes.Unforced.FracCell.FinalChain`.

## What stays open

`IsMeshData` is a hypothesis; a cell system supplies it. The proof uses its fields
`roots_exact` and `root_cells` only.
-/

@[expose] public section

namespace Breakdown

namespace CellCert

namespace CellCoordinates

open SteadyCert Assembly CellAnalysis CellFormula

theorem meshRootZero : MeshRootZeroStatement := by
  intro α _ _ k N c _ Sp M hM K r hr x _
  obtain ⟨cl, hK, hr', hpath⟩ := hM.roots_exact K r hr
  subst hK
  have hrr := eq_of_heq hr'
  subst hrr
  have hnode := (hM.root_cells cl).1.1 hpath
  obtain ⟨_, _, hR, hL⟩ := hM.root_cells cl
  unfold CellLayout.rootShifted MeshData.canonicalLeft MeshData.canonicalRight
  cases hs : M.classRootSide cl with
  | false =>
    rw [hs] at hnode
    obtain ⟨h1, h2⟩ := hL hs
    rw [hnode, h2]
    simp only [MeshData.classValue, MeshData.rootValue, hpath, hs, List.map_nil, List.sum_nil, add_zero,
      Bool.false_eq_true, ite_false, zero_mul]
    field_simp
    ring
  | true =>
    rw [hs] at hnode
    obtain ⟨h1, h2⟩ := hR hs
    rw [hnode, h2]
    simp only [MeshData.classValue, MeshData.rootValue, hpath, hs, List.map_nil, List.sum_nil, add_zero,
      ite_true, zero_mul]
    field_simp
    ring

end CellCoordinates

end CellCert

end Breakdown
