module

public import Upstream.PDEAtlas.Analysis.Calculus.DilationColumn
public import BoussinesqBlowup.Boundary.FiniteRank.Corrections
import PDE.FDeriv.Laplacian.Regularity

/-!
# The vorticity correction on an interpolation cell

## Motivation
Does the cell transport bound pay for the actual signed numerical vorticity diagonal?

## The idea
The frozen rate cancels with the same rate in the diagonal matrix. Apply the dilation
commutator to the Laplacian of the second stream corrector. The cell's two coordinate
upper bounds and its two directional derivative bounds pay for the remaining transport.

## Main results
* `FrozenProfile.abs_vorticityColumn_le` (all): the high-order price on every cell and word
  of positive length, using the numerical rate of the same frozen profile.

## Relations
Uses `PDE.abs_iteratedPartialDeriv_dilationColumn_le` and `contDiff_modeErrorCorrector`
for the vorticity diagonal paired with `FrozenProfile.numericalJetMatrix`.

## What stays open
The other residual columns, the amplitude integrals and the final stopped prefix price.
-/

public noncomputable section

open PDE PDE.Common
open scoped ContDiff

namespace Boussinesq.BoundaryBlowup

/-- The transport part of the cutoff derivative table bounds the complete dilation and rate
part of the numerical vorticity column. The other velocity products keep their own budgets. -/
theorem FrozenProfile.abs_vorticityColumn_le (P : FrozenProfile) (word : List (Fin 2))
    (order : 1 ≤ word.length) (x : ℝ^2) (radius slope : Fin 2 → ℝ) (height : ℝ)
    (coordinates : ∀ j, |x j| ≤ radius j) :
    let cutoff := laplacian modeErrorCorrector
    let jet := iteratedPartialDeriv word cutoff
    (∀ j, |partialDeriv j jet x| ≤ slope j) → |jet x| ≤ height →
    |iteratedPartialDeriv word (fun y : ℝ^2 ↦
      -P.spatialRate * (∑ j, y j * partialDeriv j cutoff y) + P.numericalVorticityRate * cutoff y -
      (P.numericalVorticityRate - 2 * P.spatialRate) *
        cutoff y) x| ≤ |P.spatialRate| * ((∑ j, radius j * slope j) + word.length * height) := by
  intro cutoff jet gradients bound
  have regular : ContDiff ℝ ∞ cutoff := contDiff_modeErrorCorrector.coordinate_laplacian (by simp)
  refine abs_iteratedPartialDeriv_dilationColumn_le regular word x _ _ 2 _ _ (by norm_num)
    (by exact_mod_cast (show 2 ≤ 2 * word.length by omega)) bound ?_
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  rw [abs_mul]
  exact mul_le_mul (coordinates j) (gradients j) (abs_nonneg _)
    ((abs_nonneg _).trans (coordinates j))

end Boussinesq.BoundaryBlowup
