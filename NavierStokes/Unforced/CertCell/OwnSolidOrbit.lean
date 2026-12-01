/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.CertCell.CellCalculusStatements
public import NavierStokes.Unforced.CertCell.AssemblyPotentialModelFrameFactsAlgebra

/-!
# The orbit of a point of a cell under rotations stays in the solid ring of that cell

For almost every point of a cell of the half plane, the whole orbit under rotations about the axis
lies in the own solid of the cell, the part of its solid ring that belongs to no other cell.
`Breakdown.CertCell.CellCalculus.orbit_mem_ownSolid` shows
`axialRot φ (planePoint p) ∈ ownSolid box K` for a point `p` of the rectangle of `K` with `r > 0`
that lies in no other rectangle. By `Breakdown.CertCell.CellCalculus.ae_own_point`, almost every
point of a cell of a valid mesh is such a point.
`NavierStokes.Unforced.CertCell.AssemblyRowExpansionLow` and
`NavierStokes.Unforced.CertCell.AssemblyPotentialModel` use both.

## Motivation

The bounds on a cell of the half plane are hypotheses on the solid ring obtained by rotating
the cell about the axis, and only on the part that belongs to no other cell. To use them at
the points `R_φ (r, 0, z)` of an orbit one must know that these points lie in that part.
This module proves it for almost every point of the cell. It serves the cell calculus of
the cell layer (question `unforced`).

## The idea

The rotation of the plane point `(r, 0, z)` by `φ` is `(r cos φ, r sin φ, z)`. Its distance
from the axis is `r` for `r ≥ 0` and its height is `z`. So for `r, z ≥ 0` it lies in the solid
ring of a box exactly when `(r, z)` lies in the rectangle of the box. The rectangles of two
different cells of a mesh meet in a set of measure zero, and the line `r = 0` has measure
zero. Hence almost every point of a rectangle has `r > 0` and lies in no other rectangle,
and its whole orbit lies in the own solid of the cell.

## Main results

* **all** `Breakdown.CertCell.CellCalculus.orbit_mem_ownSolid`: for a family of boxes, a
  valid box `K`, a point `p` of its rectangle with `r > 0` that lies in no other rectangle,
  and every `φ`, the point `R_φ (planePoint p)` lies in `ownSolid box K`.
* **all** `Breakdown.CertCell.CellCalculus.ae_own_point`: for a valid cell mesh and a cell
  `K`, almost every point of the rectangle of `K` has `r > 0` and lies in the rectangle of no
  other cell.
* **general lemma** `Breakdown.CertCell.orbit_coords` (in
  `NavierStokes.Unforced.CertCell.StatementDefsLemmas.Core`),
  `Breakdown.CertCell.CellCalculus.orbit_radius` and `Breakdown.CertCell.CellCalculus.orbit_height`:
  the coordinates, the distance from the axis and the height of `R_φ (planePoint p)`.
* **general lemma** `Breakdown.CertCell.CellCalculus.ae_off_plane`: almost every point of the
  rectangle of a box has `z ≠ 0`.

## Relations

The module imports `NavierStokes.Unforced.CertCell.CellCalculusStatements` and
`NavierStokes.Unforced.CertCell.AssemblyPotentialModelFrameFactsAlgebra`; the own solid and
the cell mesh are defined in `NavierStokes.Unforced.CertCell.StatementDefs`. The results are
used in `NavierStokes.Unforced.CertCell.AssemblyPotentialModel`,
`NavierStokes.Unforced.CertCell.AssemblyPotentialModelPoint`,
`NavierStokes.Unforced.CertCell.AssemblyRowExpansionLow`,
`NavierStokes.Unforced.CertCell.AssemblyRowExpansionLongPiece` and
`NavierStokes.Unforced.CertCell.AssemblyRowExpansionRestError`.

The module uses the shared lemma `Breakdown.CertCell.rotPlane_mem_solid` of
`NavierStokes.Unforced.CertCell.StatementDefsLemmas.Core`.

## What stays open

Nothing: the lemmas are elementary geometry and measure theory. That the rectangles of a mesh
overlap only in null sets is part of the definition of a valid cell mesh.
-/

@[expose] public section

open MeasureTheory

noncomputable section

namespace Breakdown

namespace CertCell

namespace CellCalculus

open CellCert.CellAnalysis Assembly.Internal Bridge.Internal.MeanStretch Coercive.Internal.ModeRotation
  Coercive.StretchInternal Coercive.RotationInternal

theorem orbit_radius (φ : ℝ) (p : ℝ × ℝ) (h1 : 0 ≤ p.1) :
    CellCert.CellAnalysis.cylRadius (axialRot φ (planePoint p)) = p.1 := by
  obtain ⟨c0, c1, _⟩ := orbit_coords φ p
  unfold CellCert.CellAnalysis.cylRadius
  rw [c0, c1, show (Real.cos φ * p.1) ^ 2 + (Real.sin φ * p.1) ^ 2 = p.1 ^ 2 by
    nlinarith [Real.sin_sq_add_cos_sq φ], Real.sqrt_sq h1]

/-- If a point of the half plane lies in the rectangle of the box `K` and of no other box, its orbit
under rotations about the axis lies in `ownSolid box K`. That is, for a valid box `box K`,
`p ∈ (box K).rect` with `0 < p.1` and `p ∉ (box L).rect` for every `L ≠ K`,
`axialRot φ (planePoint p) ∈ ownSolid box K` for every `φ`. -/
theorem orbit_mem_ownSolid {count : ℕ} (box : Fin count → CellBox) (K : Fin count) (hK : IsCellBox (box K))
    (p : ℝ × ℝ) (hp : p ∈ (box K).rect) (hpos : 0 < p.1) (hL : ∀ L, L ≠ K → p ∉ (box L).rect) (φ : ℝ) :
    axialRot φ (planePoint p) ∈ ownSolid box K := by
  have h2 : 0 ≤ p.2 := hK.z_order.1.trans hp.2.1
  refine ⟨(rotPlane_mem_solid _ φ p hpos.le h2).2 hp, ?_, fun L hLK h => hL L hLK ?_⟩
  · rw [orbit_radius φ p hpos.le]; exact hpos
  · exact (rotPlane_mem_solid _ φ p hpos.le h2).1 h

/-- For a valid cell mesh and a cell `K`, almost every point of the rectangle of `K` has `r > 0` and
lies in the rectangle of no other cell. -/
theorem ae_own_point (M : CellMesh) (hM : IsCellMesh M) (K : Fin M.count) :
    ∀ᵐ p ∂(volume.restrict (M.box K).rect), 0 < p.1 ∧ ∀ L, L ≠ K → p ∉ (M.box L).rect := by
  have hbox := hM.box_valid K
  have hmeas : ∀ L, MeasurableSet (M.box L).rect := fun L => measurableSet_Icc.prod measurableSet_Icc
  have hax : ∀ᵐ p ∂(volume : Measure (ℝ × ℝ)), p.1 ≠ 0 := by
    rw [ae_iff]
    simp only [not_not]
    have e : {p : ℝ × ℝ | p.1 = 0} = {0} ×ˢ Set.univ := by
      ext
      simp
    rw [e, Measure.volume_eq_prod, Measure.prod_prod]
    simp
  have hapart : ∀ᵐ p ∂(volume.restrict (M.box K).rect), ∀ L, L ≠ K → p ∉ (M.box L).rect := by
    rw [ae_all_iff]
    intro L
    by_cases hLK : L = K
    · exact Filter.Eventually.of_forall fun p h => absurd hLK h
    · have h0 : volume.restrict (M.box K).rect (M.box L).rect = 0 := by
        rw [Measure.restrict_apply (hmeas L), Set.inter_comm]
        exact hM.boxes_apart K L (Ne.symm hLK)
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with p hp _ using hp
  filter_upwards [ae_restrict_mem (hmeas K), ae_restrict_of_ae hax, hapart] with p hpK hp0 hpL
  exact ⟨lt_of_le_of_ne (hbox.r_order.1.trans hpK.1.1) (Ne.symm hp0), hpL⟩

/-- Almost every point of the rectangle of a box has `z ≠ 0`. -/
theorem ae_off_plane (B : CellBox) : ∀ᵐ p ∂(volume.restrict B.rect), p.2 ≠ 0 := by
  refine ae_restrict_of_ae ?_
  rw [ae_iff]
  simp only [not_not]
  have e : {p : ℝ × ℝ | p.2 = 0} = Set.univ ×ˢ {0} := by
    ext
    simp
  rw [e, Measure.volume_eq_prod, Measure.prod_prod]
  simp

theorem orbit_height (φ : ℝ) (p : ℝ × ℝ) : CellCert.CellAnalysis.cylHeight (axialRot φ (planePoint p)) = p.2 :=
  (orbit_coords φ p).2.2

end CellCalculus

end CertCell

end Breakdown
