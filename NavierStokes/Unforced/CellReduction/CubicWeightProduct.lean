/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.CellReduction.ReductionStatements
public import NavierStokes.Unforced.CertCell.SixthPower
import PDE.Analysis.Scalar.Powers

/-!
# A weight in L³ times a field with gradient in L²: Hölder and the sixth power bound

A measurable weight `A` and a field `w` in `L⁶` with weak gradient `G` in `L²` satisfy
`∫ A² |w|² ≤ (4/3) (∫ |A|³)^(2/3) ∫ |G|²`. `Breakdown.CertReduction.cubicWeightProductHolds` proves
this, the proposition `CubicWeightProductHolds`, from Hölder's inequality with the exponents `3/2`
and `3` and the sixth power bound `(∫ |w|⁶)^(1/3) ≤ (4/3) ∫ |∇w|²`.
`Breakdown.CertReduction.adjointQuadTerm_of` takes it as a hypothesis, and
`NavierStokes.Unforced.CellReduction.ReductionClosed` passes it to the gap and shift terms.

## Motivation

Several estimates of the folder bound `∫ A² |w|²`, where `A` is a weight that is known in `L³`
and `w` is a field that is known through its gradient. This is the cubic case of the gap, the
shift and the adjoint quadratic terms. This module proves the bound with the constant `4/3`.
It serves the cell chain, in the step from a cell system to an extended certificate
(question `unforced`).

## The idea

Hölder's inequality with the exponents `3/2` and `3` gives
`∫ A² |w|² ≤ (∫ |A|³)^(2/3) (∫ |w|⁶)^(1/3)`. The sixth power bound
`(∫ |w|⁶)^(1/3) ≤ (4/3) ∫ |∇w|²`, for fields in `L⁶` with weak gradient in `L²`, gives the
claim.

## Main results

* **general lemma** `Breakdown.CertReduction.cubicWeightProductHolds`: `CubicWeightProductHolds`.
  For `w` in `L⁶` with weak gradient `G` in `L²` and a measurable function `A` on `ℝ³`,
  `∫ A² |w|² ≤ (4/3) (∫ |A|³)^(2/3) ∫ matSq (G y) dy`.
* **general lemma** `Breakdown.continuous_matNorm` (in
  `NavierStokes.Unforced.Cert.StatementLemmas`), `Breakdown.matSq_nonneg` (in
  `NavierStokes.Unforced.Cert.StatementLemmas`): the square sum `matSq` of a matrix is continuous
  and nonnegative.

## Relations

`Breakdown.CertReduction.CubicWeightProductHolds` is defined in
`NavierStokes.Unforced.CellReduction.ReductionStatements`. The sixth power bound is
`Breakdown.sixthPowerGradientBound_four_thirds` of
`NavierStokes.Unforced.CertCell.SixthPower`. `Breakdown.CertReduction.adjointQuadTerm_of` and
`Breakdown.CertReduction.gapGradTerm_of` take the result as a hypothesis;
`NavierStokes.Unforced.CellReduction.ReductionClosed` and
`NavierStokes.Unforced.CellReduction.CellLayerBreakdownClosed` supply it.

The module uses the shared lemmas `PDE.Analysis.sq_rpow_three_halves` and `PDE.Analysis.sq_rpow_three` of
`PDE.Analysis.Scalar.Powers`.

## What stays open

Nothing: the lemma is proved in full generality as stated.
-/

open PDE.Analysis

@[expose] public section

open scoped ENNReal
open MeasureTheory

noncomputable section

namespace Breakdown

namespace CertReduction

namespace Internal

end Internal

open Internal in
/-- For `w` in `L⁶` with weak gradient `G` in `L²` and a measurable function `A` on `ℝ³`,
`∫ A² |w|² ≤ (4/3) (∫ |A|³)^(2/3) ∫ matSq (G y) dy`. This is the proposition
`CubicWeightProductHolds`, and `A` need only be measurable up to a null set. -/
theorem cubicWeightProductHolds : CubicWeightProductHolds := by
  intro w G A hwG hw6 hG hA
  have hwm : AEStronglyMeasurable w volume := hwG.1.aestronglyMeasurable
  have hGm : AEStronglyMeasurable G volume := hwG.2.1.aestronglyMeasurable
  have hFm : AEStronglyMeasurable (fun y => matSq (G y)) volume :=
    continuous_matNorm.comp_aestronglyMeasurable hGm
  have h6m : AEStronglyMeasurable (fun y => ‖w y‖ ^ 6) volume := hwm.norm.pow 6
  have hsix := sixthPowerGradientBound_four_thirds w G hwG hw6 hG
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun y => by positivity) h6m,
    integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun y => matSq_nonneg (G y))
      hFm] at hsix
  have hI6 : (∫⁻ y, ENNReal.ofReal (‖w y‖ ^ 6)) ^ ((1 : ℝ) / 3) ≤
      ENNReal.ofReal (4 / 3) * (∫⁻ y, ENNReal.ofReal (matSq (G y))) := by
    rw [← ENNReal.ofReal_toReal hw6.ne, ← ENNReal.ofReal_toReal hG.ne,
      ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by norm_num),
      ← ENNReal.ofReal_mul (by norm_num)]
    exact ENNReal.ofReal_le_ofReal hsix
  have hAm : AEMeasurable (fun y => ENNReal.ofReal (A y ^ 2)) volume :=
    (hA.aemeasurable.pow_const 2).ennreal_ofReal
  have hwm2 : AEMeasurable (fun y => ENNReal.ofReal (‖w y‖ ^ 2)) volume :=
    (hwm.aemeasurable.norm.pow_const 2).ennreal_ofReal
  have hpq : (3 / 2 : ℝ).HolderConjugate 3 := by
    rw [Real.holderConjugate_iff]
    norm_num
  have hH := ENNReal.lintegral_mul_le_Lp_mul_Lq volume hpq hAm hwm2
  have e2 : ∀ y, ENNReal.ofReal (A y ^ 2) ^ ((3 : ℝ) / 2) = ENNReal.ofReal (|A y| ^ 3) := by
    intro y
    rw [ENNReal.ofReal_rpow_of_nonneg (sq_nonneg _) (by norm_num), sq_rpow_three_halves]
  have e3 : ∀ y, ENNReal.ofReal (‖w y‖ ^ 2) ^ (3 : ℝ) = ENNReal.ofReal (‖w y‖ ^ 6) := by
    intro y
    rw [ENNReal.ofReal_rpow_of_nonneg (sq_nonneg _) (by norm_num), sq_rpow_three]
  simp only [Pi.mul_apply, e2, e3] at hH
  rw [show (1 : ℝ) / (3 / 2) = 2 / 3 by norm_num] at hH
  calc (∫⁻ y, ENNReal.ofReal (A y ^ 2 * ‖w y‖ ^ 2))
      = ∫⁻ y, ENNReal.ofReal (A y ^ 2) * ENNReal.ofReal (‖w y‖ ^ 2) := by
        congr 1
        funext y
        exact ENNReal.ofReal_mul (sq_nonneg _)
    _ ≤ (∫⁻ y, ENNReal.ofReal (|A y| ^ 3)) ^ ((2 : ℝ) / 3) *
        (∫⁻ y, ENNReal.ofReal (‖w y‖ ^ 6)) ^ ((1 : ℝ) / 3) := hH
    _ ≤ (∫⁻ y, ENNReal.ofReal (|A y| ^ 3)) ^ ((2 : ℝ) / 3) *
        (ENNReal.ofReal (4 / 3) * (∫⁻ y, ENNReal.ofReal (matSq (G y)))) := by
        gcongr
    _ = ENNReal.ofReal (4 / 3) * (∫⁻ y, ENNReal.ofReal (|A y| ^ 3)) ^ ((2 : ℝ) / 3) *
        (∫⁻ y, ENNReal.ofReal (matSq (G y))) := by
        ring

end CertReduction

end Breakdown
