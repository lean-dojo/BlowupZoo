/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Stability.Nonlocal.Canonical.ReserveCells.Inputs
public import PDE.Analysis.Approximation.Splines.AssembledPolynomialSpline

/-!
# Closed-cell coverage for a consecutive block of paper panels

The existing finite-mesh coverage theorem includes every knot, including the
two outer endpoints of the block. This converts a family of certified cell
bounds into a bound on a closed real interval.
-/

@[expose] public section

noncomputable section

open Set CAS.Splines CAS.Continuum
open DeGregorio.Certificates.Residual

namespace DeGregorio.Stability.Nonlocal.Canonical.ReserveCells

private def blockMesh (base count : ℕ) : StrictKnotMesh count :=
  ⟨fun i ↦ ((base + i.val : ℕ) : ℝ) / 800, by
    intro i j hij
    apply div_lt_div_of_pos_right _ (by norm_num)
    exact_mod_cast Nat.add_lt_add_left hij base⟩

/-- Every point of a closed block interval belongs to one of its closed paper cells. -/
theorem exists_cell_mem_block {base count : ℕ} (hcount : 0 < count)
    (hbound : base + count ≤ 8000) {x : ℝ}
    (hx : x ∈ Icc ((base : ℝ) / 800) (((base + count : ℕ) : ℝ) / 800)) :
    ∃ i : Fin 8000, base ≤ i.val ∧ i.val < base + count ∧
      (referencePanelCell i).MemReal x := by
  have hx' : x ∈ Icc ((blockMesh base count).knot 0)
      ((blockMesh base count).knot (Fin.last count)) := by
    simpa only [blockMesh, StrictKnotMesh.knot, Fin.val_zero, Fin.val_last, Nat.add_zero]
      using hx
  obtain ⟨j, hj⟩ := (blockMesh base count).exists_mem_panel_of_mem_Icc hcount hx'
  refine ⟨⟨base + j.val, by omega⟩, by dsimp; omega, by dsimp; omega, ?_⟩
  simpa [referencePanelCell, RationalInterval.MemReal, panelLeftQ, panelRightQ,
    blockMesh, StrictKnotMesh.panelLeft, StrictKnotMesh.panelRight, StrictKnotMesh.knot,
    Nat.cast_add, add_assoc] using hj

end DeGregorio.Stability.Nonlocal.Canonical.ReserveCells
