/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.CertCell.AssemblyRowParts
public import NavierStokes.Unforced.CertCell.AssemblyModelLabels
import PDE.Analysis.Scalar.Sums

/-!
# The deactivated piece of a row is the sum of its group pieces

A row of a cell couples with modes that the cell neither resolves nor keeps in its band, the
deactivated modes. The main result is `Breakdown.CertCell.Assembly.deactSplit_holds`: the
proposition `DeactSplitHolds`, that under `PotentialConditions` and `RowFunctionalConditions` the
deactivated piece `deactPiece` of each row is the sum over the groups `j` of `deactGroupPiece j`.
`NavierStokes.Unforced.CertCell.CellLayerClosed` passes it to
`Breakdown.CertCell.Assembly.rowMomentExpansion_of_parts`.

## Motivation

A row of a cell couples, through the harmonics of the given profile, with modes that the cell
neither resolves nor keeps in its band (deactivated modes). The row identity has one
deactivated piece, a sum over the harmonics; the bounds are proved group by group. This module
proves that the piece is the sum of the group pieces. It serves the cell calculus of the chain
from a cell system (question `unforced`): the row moment expansion.

## The idea

The deactivated piece of the row with label `ℓ` is the sum over the harmonic labels `α` with
`ℓ - α` deactivated of the moment of the mode `ℓ - α` against the cross test built from the
model at `α`. A term can be nonzero only if `α` is a label of the model. Then the condition
`rows_groups_cover` gives a group `j` with `ℓ - α` among its row partners and `α` among its
harmonics, and the group is unique because the harmonics of different groups are disjoint. The
partners of a group are leak modes, which are deactivated. So the sum over `α` can be
regrouped as the sum over the groups `j` and their partners `ι' = ℓ - α`.

## Main results

* **all** `Breakdown.CertCell.Assembly.deactSplit_holds`: the proposition `DeactSplitHolds`.
  Its hypotheses are `CellStatesIn`, `AssemblyRegular`, `TrueFieldRegular`,
  `PotentialConditions`, `RowConditions` and `RowFunctionalConditions`. For every cell, cell
  tuple and row `i`, `deactPiece` at `i` equals the sum over the groups `j` of
  `deactGroupPiece j` at `i`.

## Relations

`Breakdown.CertCell.Assembly.DeactSplitHolds`, `deactPiece` and `deactGroupPiece` are stated
in `NavierStokes.Unforced.CertCell.AssemblyRowParts`. The module uses the vanishing of the
model outside its labels from `NavierStokes.Unforced.CertCell.AssemblyModelLabels`.
`NavierStokes.Unforced.CertCell.CellLayerClosed` passes `deactSplit_holds` to
`Breakdown.CertCell.Assembly.rowMomentExpansion_of_parts`.

The module uses the shared lemma `Breakdown.CertCell.labelHarmonic_neg` of
`NavierStokes.Unforced.CertCell.StatementDefsLemmas.Core`.

The module uses the shared lemmas `PDE.Analysis.sum_ite_eq_sum_sum_of_disjoint` and
`PDE.Analysis.sum_ite_sub_mem_eq_sum_ite` of `PDE.Analysis.Scalar.Sums`.

## What stays open

The covering of the couplings by groups (`rows_groups_cover`), the disjointness of the group
harmonics and the inclusion of the partners in the leak modes are conditions on the entries
of a cell system, assumed through `PotentialConditions` and `RowFunctionalConditions`.
-/

open PDE.Analysis

@[expose] public section

noncomputable section

namespace Breakdown

namespace CertCell

namespace Assembly

namespace RowStageDeact.Internal

end RowStageDeact.Internal

open RowStageDeact.Internal in
/-- The proposition `DeactSplitHolds`. Its hypotheses are `CellStatesIn`, `AssemblyRegular`,
`TrueFieldRegular`, `PotentialConditions`, `RowConditions` and `RowFunctionalConditions`. For every
cell, cell tuple and row `i`, `deactPiece` at `i` equals the sum over the groups `j` of
`deactGroupPiece j` at `i`. -/
theorem deactSplit_holds : DeactSplitHolds := by
  intro k C nE nM D R A P S _ _ _ hP hR hF K q v G H g κ F Pg _ i
  classical
  set PK := P.potential K with hPK
  set ℓ := (A.blocks K).rowLabel i with hℓ
  have hsym : ∀ α, α ∈ PK.harmonicLabels → -α ∈ PK.harmonicLabels := by
    intro α hα
    rw [hPK, hP.labels_iff] at hα ⊢
    rw [labelHarmonic_neg]
    exact hP.model_harmonics.symmetric _ hα
  have key := sum_ite_eq_sum_sum_of_disjoint (β := ℂ) ℓ PK.harmonicLabels
    (fun ι' => ι' ∉ D.mesh.resolved K ∧ ι' ∉ D.mesh.band K) PK.groupHarmonics PK.rowPartners
    (fun α => ∫ p in (D.mesh.box K).rect, (p.1 : ℂ) * ∑ c, bandProfile D (ℓ - α) v G p c * (starRingEnd ℂ)
      (crossTest (modelVelocity D K α p) (modelVorticity D K α p) (rowTestValue D K (A.blocks K) i p) c))
    (fun α _ hd hf => by
      have hmα : α ∈ modelLabels D K := by
        by_contra hmα
        apply hf
        refine MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero (fun p hp => ?_)
        have hz := modelPlaneValues_eq_zero_of_not_mem D K α (hP.velocity_off_labels K α)
          (hP.vorticity_off_labels K α) (hP.strain_off_labels K α) (hP.vorticity_grad_off_labels K α) hmα p hp
        have e1 : modelVelocity D K α p = 0 := funext fun a => hz.1 a
        have e2 : modelVorticity D K α p = 0 := funext fun a => hz.2.1 a
        simp [e1, e2, crossTest, CellCert.CellAnalysis.pairVec]
      obtain ⟨j, hjT, hjU⟩ := hF.rows_groups_cover K ℓ (hR.label_tested K i) (ℓ - α) hd.1 hd.2
        (by rw [sub_sub_cancel]; exact hmα)
      exact ⟨j, hjT, by rwa [sub_sub_cancel] at hjU⟩)
    (fun j j' α hj hj' => hP.group_disjoint K j j' α hj hj')
    (fun j ι hι => by
      have hleak := hF.partners_leak K j hι
      exact ⟨hP.leak_unresolved K ι hleak, Finset.disjoint_left.mp (hP.leak_not_band K) hleak⟩)
    (fun j α hα => by simpa using hsym _ (hP.group_in_labels K j α hα))
  unfold deactPiece deactGroupPiece
  convert key using 2 with j _ ι _
  · simp only [sub_sub_cancel, hℓ]

end Assembly

end CertCell

end Breakdown
