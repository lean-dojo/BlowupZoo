/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.CertCell.AssemblyStatements
import PDE.Analysis.Topology.Series

/-!
# The half plane form is the sum of its parts on the cells and on the exterior

The coercive form of the cell layer is an integral over `halfPlane`, the set `r > 0`, `z > 0`, while
the cell calculus bounds one cell at a time. `Breakdown.CertCell.Assembly.formSplit_holds` splits
the form along a valid mesh: `formPos = ∑ K, cellPos K + extPos` and
`formNeg = ∑ K, cellNeg K + extNeg`, with the exterior of the mesh as the last part. The boxes of a
valid mesh overlap in null sets, and the two axes are a null set.
`NavierStokes.Unforced.CertCell.CellLayerPartStages` passes the identity to
`Breakdown.CertCell.Assembly.initialStateHolds_of_split`.

## Motivation

The coercive form of the cell layer is an integral over the set `r > 0`, `z > 0` of the half
plane, which the library calls `halfPlane`. The bounds of the cell calculus are stated on one
cell at a time. This module splits the form along the mesh. It serves the cell layer
(question `unforced`), in the bound of the half plane form by the cell forms.

## The idea

The positive part `formPos` and the negative part `formNeg` of the form are sums over the
modes of integrals over `halfPlane` of nonnegative functions, plus the integral of the
positive or negative part of the mean stretch. The boxes of a valid mesh lie in the closed
quadrant `r ≥ 0`, `z ≥ 0` and overlap in null sets; the exterior is the rest of the closed
quadrant; the two axes are a null set. So the integral over `halfPlane` of a nonnegative
function is the sum of its integrals over the boxes plus its integral over the exterior. The
sums over modes and over cells are then exchanged.

## Main results

* **all** `Breakdown.CertCell.Assembly.formSplit_holds`: the proposition `FormSplitHolds`.
  For cell layer data with a valid mesh and all `q`, `v`, `G`, `H`:
  `formPos = ∑ K, cellPos K + extPos` and `formNeg = ∑ K, cellNeg K + extNeg`.
* **general lemma** `Breakdown.CertCell.Assembly.Internal.lintegral_halfPlane_split`: for a valid
  mesh and a function `f` with values in `[0, ∞]`, the integral of `f` over `halfPlane` is
  the sum of its integrals over the boxes plus its integral over the exterior in `halfPlane`.
* **general lemma** `Breakdown.CellCert.CellAnalysis.rect_meas` (in
  `NavierStokes.Unforced.FracCell.StatementDefsLemmas.CellAnalysis`),
  `Breakdown.CertCell.Assembly.Internal.rect_sub`: the rectangle of a box is measurable, and the
  rectangle of a valid box lies in the closed quadrant.
* **general lemma** `Breakdown.CertCell.Assembly.Internal.axes_null`: the closed quadrant minus
  `halfPlane` has measure zero.

## Relations

The proposition `Breakdown.CertCell.Assembly.FormSplitHolds` is stated in
`NavierStokes.Unforced.CertCell.AssemblyStatements`.
`NavierStokes.Unforced.CertCell.CellLayerPartStages` passes
`Breakdown.CertCell.Assembly.formSplit_holds` to
`Breakdown.CertCell.Assembly.initialStateHolds_of_split`. The lemma `rect_measurable` is used
by four modules of the potential stage, among them
`NavierStokes.Unforced.CertCell.AssemblyPotentialStageLeaf`.

The module uses the shared lemmas `PDE.Analysis.tsum_sum_add_eq_sum_tsum_add` of
`PDE.Analysis.Topology.Series`.

## What stays open

Nothing: the identity holds for every valid mesh. That the mesh is valid (`IsCellMesh`) is a
condition of a cell system.
-/

open PDE.Analysis

@[expose] public section

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace Breakdown

namespace CertCell

namespace Assembly

namespace Internal

/-- The closed quadrant `CellMesh.closedHalfPlane` (`r ≥ 0`, `z ≥ 0`) minus the open quadrant
`halfPlane` (`r > 0`, `z > 0`) has measure zero. -/
theorem axes_null : volume (CellMesh.closedHalfPlane \ halfPlane) = 0 := by
  have hsub : CellMesh.closedHalfPlane \ halfPlane ⊆
      (({0} : Set ℝ) ×ˢ (Set.univ : Set ℝ)) ∪ ((Set.univ : Set ℝ) ×ˢ ({0} : Set ℝ)) := by
    rintro ⟨a, b⟩ ⟨⟨ha, hb⟩, hn⟩
    simp only [Set.mem_Ici] at ha hb
    simp only [halfPlane, Set.mem_prod, Set.mem_Ioi, not_and_or, not_lt] at hn
    rcases hn with h | h
    · exact Or.inl ⟨le_antisymm h ha, Set.mem_univ _⟩
    · exact Or.inr ⟨Set.mem_univ _, le_antisymm h hb⟩
  refine measure_mono_null hsub (measure_union_null ?_ ?_)
  · rw [Measure.volume_eq_prod, Measure.prod_prod]; simp
  · rw [Measure.volume_eq_prod, Measure.prod_prod]; simp

theorem rect_sub (K : CellCert.CellAnalysis.CellBox) (hK : CellCert.CellAnalysis.IsCellBox K) :
    K.rect ⊆ CellMesh.closedHalfPlane := by
  rintro ⟨a, b⟩ ⟨⟨ha, _⟩, ⟨hb, _⟩⟩
  exact ⟨le_trans hK.r_order.1 ha, le_trans hK.z_order.1 hb⟩

/-- For a valid mesh `M`, the integral of `f ≥ 0` over `halfPlane` is the sum of its integrals over
the boxes of `M` plus that over `M.exterior ∩ halfPlane`. Here `f` has values in `[0, ∞]`, and the
exterior is the closed quadrant minus the rectangles of the boxes. -/
theorem lintegral_halfPlane_split (M : CellMesh) (hM : IsCellMesh M) (f : ℝ × ℝ → ℝ≥0∞) :
    (∫⁻ p in halfPlane, f p) = (∑ K, ∫⁻ p in (M.box K).rect, f p) + ∫⁻ p in M.exterior ∩ halfPlane, f p := by
  have hR : MeasurableSet M.region := MeasurableSet.iUnion fun K => CellCert.CellAnalysis.rect_meas (M.box K)
  have hdiff : halfPlane \ M.region = M.exterior ∩ halfPlane := by
    ext p
    constructor
    · rintro ⟨hp, hn⟩
      refine ⟨⟨?_, hn⟩, hp⟩
      exact ⟨Set.mem_Ici.mpr (le_of_lt (Set.mem_Ioi.mp hp.1)), Set.mem_Ici.mpr (le_of_lt (Set.mem_Ioi.mp hp.2))⟩
    · rintro ⟨⟨_, hn⟩, hp⟩
      exact ⟨hp, hn⟩
  have hae : (halfPlane ∩ M.region : Set (ℝ × ℝ)) =ᵐ[volume] M.region := by
    rw [ae_eq_set]
    constructor
    · rw [Set.sdiff_eq_empty.mpr Set.inter_subset_right]; exact measure_empty
    · refine measure_mono_null ?_ axes_null
      rintro p ⟨hp, hn⟩
      obtain ⟨K, hK⟩ := Set.mem_iUnion.mp hp
      exact ⟨rect_sub (M.box K) (hM.box_valid K) hK, fun h => hn ⟨h, hp⟩⟩
  have hunion : (∫⁻ p in M.region, f p) = ∑ K, ∫⁻ p in (M.box K).rect, f p := by
    rw [CellMesh.region, lintegral_iUnion₀ (fun K => (CellCert.CellAnalysis.rect_meas (M.box K)).nullMeasurableSet)
      (fun K L hKL => hM.boxes_apart K L hKL), tsum_fintype]
  rw [← lintegral_inter_add_sdiff f halfPlane hR, hdiff, setLIntegral_congr hae, hunion]

end Internal

open CellCalculus in
/-- The proposition `FormSplitHolds`. For cell layer data with a valid mesh and all `q`, `v`, `G`,
`H`: `formPos = ∑ K, cellPos K + extPos` and `formNeg = ∑ K, cellNeg K + extNeg`. -/
theorem formSplit_holds : FormSplitHolds := by
  intro k C nE nM D hM q v G H
  have hs := Internal.lintegral_halfPlane_split D.mesh hM
  constructor
  · simp only [CellLayerData.formPos, hs]
    exact tsum_sum_add_eq_sum_tsum_add _ _ _ _
  · simp only [CellLayerData.formNeg, hs]
    exact tsum_sum_add_eq_sum_tsum_add _ _ _ _

end Assembly

end CertCell

end Breakdown
