/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import Mathlib
public import NavierStokes.Unforced.CertCell.CreditEvalStatements
public import NavierStokes.Unforced.CertCell.ModeConjugate
public import PDE.Analysis.MeasureTheory.Integral

/-!
# The credit forms of all patches are paid by the credit shares of the cells

The initial state of the tree contains twice the credit form of each patch, and the cells have set
aside credit shares for it. `Breakdown.CertCell.creditLeavesBound` shows that the shares cover the
forms, the proposition `CreditEval.CreditLeavesBoundHolds`, if `Bridge.CreditPatchBoundHolds` and
`CreditEval.CreditEvalMatchesHolds` hold. The bound is that twice the sum of the credit forms at the
credit data of the cell states is at most `∑ K, creditShare D R K v`, for a valid mesh, a mode class
and `CreditEvalConditions D R`. `NavierStokes.Unforced.CertCell.CellLayerClosed` supplies the two
hypotheses.

## Motivation

The initial state of the tree contains twice the credit form of each patch. The cells have
set aside a credit share for it in their form bounds. Does the sum of the shares cover the
sum of the credit forms? This module proves that it does. It serves the initial state bound
of the cell layer (question `unforced`).

## The idea

For one patch, the credit data of the cell states are the plane data of the patch, and the
credit bound of a patch gives `credit(data) ≤ ∫_patch charge |v_ξ|² r`, with `ξ` the reflected
label of the patch. The patch lies in the union of the cells, so the integral of this
nonnegative function over the patch is at most the sum of its integrals over the parts of
the patch in the cells. The mode of index `−ξ` is the conjugate of the mode of index `ξ`, so
`2 |v_ξ|² = |v_ξ|² + |v_{−ξ}|²`, which is the integrand of the credit share. Exchanging the sums
over patches and cells gives the claim.

## Main results

* **all** `Breakdown.CertCell.creditLeavesBound`: if `Bridge.CreditPatchBoundHolds` and
  `CreditEval.CreditEvalMatchesHolds` hold, then `CreditEval.CreditLeavesBoundHolds` holds.

## Relations

The propositions are defined in `NavierStokes.Unforced.CertCell.BridgeCreditStatements` and
`NavierStokes.Unforced.CertCell.CreditEvalStatements`. The proof uses
`Breakdown.CertCell.Bridge.modeConjugate` (`NavierStokes.Unforced.CertCell.ModeConjugate`).
`Breakdown.CertCell.creditLeavesBound_closed` (`NavierStokes.Unforced.CertCell.CellLayerClosed`)
supplies the two hypotheses.

The module uses the shared lemmas `PDE.Analysis.setIntegral_le_sum_inter_of_cover` of
`PDE.Analysis.MeasureTheory.Integral`.

## What stays open

The two hypotheses are proved in `NavierStokes.Unforced.CertCell.CreditPatchBound` and
`NavierStokes.Unforced.CertCell.CreditEvalLinks`. The conditions on the patches (valid patches
that lie in the mesh) are conditions on the data of a cell system.
-/

open PDE.Analysis

@[expose] public section

open MeasureTheory

noncomputable section

namespace Breakdown

namespace CertCell

/-- If `Bridge.CreditPatchBoundHolds` and `CreditEval.CreditEvalMatchesHolds` hold, then
`CreditEval.CreditLeavesBoundHolds` holds. The conclusion says that for a cell mesh, a mode class
and `CreditEvalConditions D R`, twice the sum over `j` of the credit forms of the patches
`R.creditPatch j` at `creditData D R j v G H Pg κ ζ η` is at most `∑ K, creditShare D R K v`, for
every perturbation. The first hypothesis bounds the credit form of a credit patch at its data by the
integral over its region of the charge times the squared velocity mode, and the second says that
`creditData` is the data of the patch. -/
theorem creditLeavesBound (hP : Bridge.CreditPatchBoundHolds) (hR : CreditEval.CreditEvalMatchesHolds) :
    CreditEval.CreditLeavesBoundHolds := by
  intro k C nE nM D R _hmesh hclass hchk q hq v G H g hpert Pg κ ζ η
  have hconj : ∀ (ξ : ℤ × ℤ) (p : ℝ × ℝ),
      cnormSq (modeVel (-ξ) v 0 (planePoint p)) = cnormSq (modeVel ξ v 0 (planePoint p)) := by
    intro ξ p
    rw [(Bridge.modeConjugate v G H ξ 0 (planePoint p)).1]
    unfold cnormSq
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Pi.star_apply, norm_star]
  have hbound : ∑ j, Coupling.quadForm (R.creditPatch j).credit (CreditEval.creditData D R j v G H Pg κ ζ η)
      ≤ ∑ j, ∑ K, ∫ p in (R.creditPatch j).region ∩ (D.mesh.box K).rect,
        (R.creditPatch j).charge p * cnormSq (modeVel (flipLabel (R.creditPatch j).label) v 0 (planePoint p)) * p.1 := by
    calc _ ≤ ∑ j, ∫ p in (R.creditPatch j).region,
          (R.creditPatch j).charge p * cnormSq (modeVel (flipLabel (R.creditPatch j).label) v 0 (planePoint p)) * p.1 :=
          Finset.sum_le_sum fun j _ => by
            rw [hR D R hchk q hq v G H g hpert Pg κ ζ η j]
            exact hP _ (hchk.patches_valid j) _ _ v G H g hpert hclass.flip
      _ ≤ _ :=
          Finset.sum_le_sum fun j _ => by
            have hv := hchk.patches_valid j
            apply setIntegral_le_sum_inter_of_cover
            · exact measurableSet_Icc.prod measurableSet_Icc
            · intro K
              exact measurableSet_Icc.prod measurableSet_Icc
            · exact hchk.region_in_mesh j
            · intro p hp
              have h1 : (R.creditPatch j).inner ≤ p.1 := hp.1.1
              have hc : 0 < (R.creditPatch j).charge p :=
                lt_of_lt_of_le hv.charge_lower_pos (hv.charge_between p).1
              have hn : 0 ≤ cnormSq (modeVel (flipLabel (R.creditPatch j).label) v 0 (planePoint p)) :=
                Finset.sum_nonneg fun b _ => sq_nonneg _
              have hr : 0 ≤ p.1 := le_trans hv.inner_pos.le h1
              positivity
  calc _ ≤ 2 * ∑ j, ∑ K, ∫ p in (R.creditPatch j).region ∩ (D.mesh.box K).rect,
        (R.creditPatch j).charge p * cnormSq (modeVel (flipLabel (R.creditPatch j).label) v 0 (planePoint p)) * p.1 :=
        mul_le_mul_of_nonneg_left hbound (by norm_num)
    _ = ∑ j, ∑ K, ∫ p in (R.creditPatch j).region ∩ (D.mesh.box K).rect,
        (R.creditPatch j).charge p * (cnormSq (modeVel (flipLabel (R.creditPatch j).label) v 0 (planePoint p))
          + cnormSq (modeVel (-(flipLabel (R.creditPatch j).label)) v 0 (planePoint p))) * p.1 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun K _ => ?_
        rw [← integral_const_mul]
        refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
        dsimp only
        rw [hconj]
        ring
    _ = _ := by
        rw [Finset.sum_comm]
        rfl

end CertCell

end Breakdown
