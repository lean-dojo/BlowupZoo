/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import Mathlib
public import NavierStokes.Unforced.CellReduction.ReductionStatements
public import NavierStokes.Unforced.Cert.StatementLemmas
public import NavierStokes.Unforced.CertCell.StatementDefsLemmas.Core
import PDE.Spaces.Sobolev.Inequalities.Ladyzhenskaya.LineProduct
public import PDE.Analysis.ENNReal.Basic
public import PDE.Analysis.Scalar.Powers

/-!
# The quadratic term against an adjoint field, bounded by the weighted energy

The pairing of the quadratic term `(∇v) v` of a perturbation with a measurable field `ζ` is bounded
by a multiple of the weighted energy, from an `L²` or an `L³` bound `z` of `ζ` on each time slice.
`Breakdown.CertReduction.adjointQuadTerm_of` shows
`∫₀¹ ∫ |(∇v) v| |ζ| ≤ adjointQuadCoeff w₀ cubic · z · E`, with `E` the weighted energy, if five
propositions of analysis hold. `NavierStokes.Unforced.CellReduction.CellLayerBreakdownClosed`
applies it to their proofs, for the clause `adjoint_quadratic`.

## Motivation

The clause `adjoint_quadratic` of an extended certificate bounds the pairing of the quadratic
term `(∇v) v` of a perturbation with an adjoint field `ζ` by a multiple of the weighted energy.
This module proves the integral bound behind it, from an `L²` or an `L³` bound of `ζ` on each
time slice. It serves the cell chain, in the step from a cell system to an extended
certificate (question `unforced`).

## The idea

If `‖ζ σ‖_{L²} ≤ z`, then on a slice `∫ |(∇v) v| |ζ| ≤ ‖v‖_∞ ‖∇v‖ z`, and
`‖v‖_∞² ≤ s² (‖Δv‖² + w₀ ‖∇v‖²)` with `s = supBoundFactor w₀`. If `‖ζ σ‖_{L³} ≤ z`, then
`∫ |∇v| |v| |ζ| ≤ ‖∇v‖ (∫ |ζ|² |v|²)^(1/2)` and `∫ |ζ|² |v|² ≤ (4/3) z² ‖∇v‖²` by the cubic
weight product. In both cases the slice integral is at most a coefficient times `z` times the
slice energy `‖Δv‖² + w₀ ‖∇v‖²`, and integration over the period gives the claim. The
coefficient is `s/√w₀` in the first case and `2/(√3 w₀)` in the second.

## Main results

* **all** `Breakdown.CertReduction.adjointQuadTerm_of`: the propositions `MatrixFactsHolds`,
  `PerturbationSliceHolds`, `EnergyBoundsHolds`, `CubicWeightProductHolds` and
  `PeriodGlueHolds` imply `AdjointQuadTermHolds`. That is: for `w₀ > 0`, `z ≥ 0`, a
  perturbation `v` with gradient `G` and a measurable field `ζ` with `‖ζ σ‖_{L²} ≤ z` for all
  `σ` (with `‖ζ σ‖_{L³} ≤ z` when the flag `cubic` is set),
  `∫₀¹ ∫ |G v| |ζ| ≤ adjointQuadCoeff w₀ cubic · z · weightedEnergy w₀ G H`.

and 9 further lemmas.

## Relations

The propositions are defined in `NavierStokes.Unforced.CellReduction.ReductionStatements`;
`Breakdown.CertReduction.adjointQuadCoeff` and `Breakdown.CertReduction.AdjointSizeBound` are
defined in `NavierStokes.Unforced.CertCell.StatementDefs`.
`Breakdown.CertReduction.cubicWeightProductHolds` proves one of the hypotheses.
`Breakdown.CertReduction.adjointQuadraticBridge_of` uses the conclusion;
`NavierStokes.Unforced.CellReduction.CellLayerBreakdownClosed` composes them.

The module uses the shared lemmas `Breakdown.energy_lt_top` of
`NavierStokes.Unforced.Cert.StatementLemmas`, and `Breakdown.CertReduction.coeff_nonneg` of
`NavierStokes.Unforced.CertCell.StatementDefsLemmas.Core`.

The module uses the shared lemmas `SobolevSpace.Inequalities.lintegral_mul_sq_le` of
`PDE.Spaces.Sobolev.Inequalities.Ladyzhenskaya.LineProduct`.

## What stays open

The theorem is an implication from five propositions of analysis, which other modules of the
folder prove. The bound `z` of the field `ζ` is a hypothesis.
-/

open PDE.Analysis

@[expose] public section

open scoped ContDiff ENNReal
open MeasureTheory

noncomputable section

namespace Breakdown

namespace CertReduction

namespace AdjointQuadInternal

theorem columnSquares_le_energy (w₀ : ℝ) (hw : 0 ≤ w₀) (G : Space → (Space →L[ℝ] Space))
    (H : Space → (Space →L[ℝ] Space →L[ℝ] Space)) :
    ENNReal.ofReal w₀ * (∫⁻ y, ENNReal.ofReal (matSq (G y))) ≤
      ∫⁻ y, ENNReal.ofReal (‖secondDerivTrace (H y)‖ ^ 2 + w₀ * matSq (G y)) := by
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun y => ?_
  rw [← ENNReal.ofReal_mul hw]
  exact ENNReal.ofReal_le_ofReal (le_add_of_nonneg_left (sq_nonneg _))

theorem opNorm_sq_le_lintegral (h0 : OperatorSquareBoundHolds) (G : Space → (Space →L[ℝ] Space)) :
    (∫⁻ y, ENNReal.ofReal (‖G y‖ ^ 2)) ≤ ∫⁻ y, ENNReal.ofReal (matSq (G y)) :=
  lintegral_mono fun y => ENNReal.ofReal_le_ofReal (h0 (G y))

end AdjointQuadInternal

open AdjointQuadInternal in
/-- `MatrixFactsHolds`, `PerturbationSliceHolds`, `EnergyBoundsHolds`, `CubicWeightProductHolds` and
`PeriodGlueHolds` imply `AdjointQuadTermHolds`. That is: for `w₀ > 0`, `z ≥ 0`, a perturbation `v`
with gradient `G` and a measurable field `ζ` with `‖ζ σ‖_{L²} ≤ z` for all `σ`, or with
`‖ζ σ‖_{L³} ≤ z` for all `σ` when the flag `cubic` is set, `∫₀¹ ∫ |G v| |ζ| ≤ adjointQuadCoeff w₀
cubic · z · weightedEnergy (fun _ => w₀) G H`. -/
theorem adjointQuadTerm_of (h0 : MatrixFactsHolds) (h2 : PerturbationSliceHolds)
    (h3 : EnergyBoundsHolds) (h4 : CubicWeightProductHolds) (h5 : PeriodGlueHolds) :
    AdjointQuadTermHolds := by
  intro Γ P w₀ z cubic v G H g ζ hw hz hp hζ hsize
  have hfin := energy_lt_top hw.le hp
  have hc : 0 ≤ adjointQuadCoeff w₀ cubic * z := mul_nonneg (coeff_nonneg hw cubic) hz
  have key : ∀ᵐ σ, (∫⁻ y, ENNReal.ofReal (‖G σ y (v σ y)‖ * ‖ζ σ y‖)) ≤
      ENNReal.ofReal (adjointQuadCoeff w₀ cubic * z) *
        ∫⁻ y, ENNReal.ofReal (‖secondDerivTrace (H σ y)‖ ^ 2 + w₀ * matSq (G σ y)) := by
    filter_upwards [h2 Γ P v G H g hp, h3.1 Γ P w₀ v G H g hw hp,
      hp.measurable_velocity.prodMk_left, hp.measurable_gradient.prodMk_left,
      hζ.prodMk_left] with σ hσ hsup hvs hGs hζs
    have hvm : AEStronglyMeasurable (fun y => v σ y) volume := hvs
    have hGm : AEStronglyMeasurable (fun y => G σ y) volume := hGs
    have hζm : AEStronglyMeasurable (fun y => ζ σ y) volume := hζs
    have hXY := columnSquares_le_energy w₀ hw.le (G σ) (H σ)
    have hGX := opNorm_sq_le_lintegral h0.1 (G σ)
    apply (ENNReal.pow_le_pow_left_iff two_ne_zero).1
    cases cubic with
    | false =>
      have hk : adjointQuadCoeff w₀ false = supBoundFactor w₀ / Real.sqrt w₀ := rfl
      rw [hk]
      have ha : 0 ≤ supBoundFactor w₀ := by unfold supBoundFactor; positivity
      have hcn : 0 ≤ supBoundFactor w₀ / Real.sqrt w₀ * z := by positivity
      have hb : (∫⁻ y, ENNReal.ofReal (‖ζ σ y‖ ^ 2)) ≤ ENNReal.ofReal (z ^ 2) := by
        have h := hsize σ
        simpa [AdjointSizeBound] using h
      have hE := sliceEnergy_le (fun y => ‖secondDerivTrace (H σ y)‖ ^ 2) (fun y => matSq (G σ y))
        hw.le (fun _ => sq_nonneg _) (fun _ => matSq_nonneg _)
      set E : ℝ := (∫ y, ‖secondDerivTrace (H σ y)‖ ^ 2) + w₀ * (∫ y, matSq (G σ y)) with hEdef
      set X : ℝ≥0∞ := ∫⁻ y, ENNReal.ofReal (matSq (G σ y)) with hXdef
      set Y : ℝ≥0∞ := ∫⁻ y, ENNReal.ofReal (‖secondDerivTrace (H σ y)‖ ^ 2 + w₀ * matSq (G σ y))
        with hYdef
      have hmF : AEMeasurable (fun y => ENNReal.ofReal (‖G σ y‖ * ‖v σ y‖)) volume :=
        (hGm.norm.mul hvm.norm).aemeasurable.ennreal_ofReal
      have hmZ : AEMeasurable (fun y => ENNReal.ofReal ‖ζ σ y‖) volume :=
        hζm.norm.aemeasurable.ennreal_ofReal
      have hcs := SobolevSpace.Inequalities.lintegral_mul_sq_le hmF hmZ
      have hF2 : (∫⁻ y, ENNReal.ofReal (‖G σ y‖ * ‖v σ y‖) ^ 2) ≤
          X * ENNReal.ofReal (supBoundFactor w₀ ^ 2 * E) := by
        calc (∫⁻ y, ENNReal.ofReal (‖G σ y‖ * ‖v σ y‖) ^ 2)
              ≤ ∫⁻ y, ENNReal.ofReal (‖G σ y‖ ^ 2) * ENNReal.ofReal (supBoundFactor w₀ ^ 2 * E) := by
                refine lintegral_mono_ae ?_
                filter_upwards [hsup] with y hy
                rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (sq_nonneg _)]
                refine ENNReal.ofReal_le_ofReal ?_
                rw [mul_pow]
                exact mul_le_mul_of_nonneg_left hy (sq_nonneg _)
          _ = (∫⁻ y, ENNReal.ofReal (‖G σ y‖ ^ 2)) * ENNReal.ofReal (supBoundFactor w₀ ^ 2 * E) :=
                lintegral_mul_const' _ _ ENNReal.ofReal_ne_top
          _ ≤ X * ENNReal.ofReal (supBoundFactor w₀ ^ 2 * E) := by gcongr
      have hZ2 : (∫⁻ y, ENNReal.ofReal ‖ζ σ y‖ ^ 2) ≤ ENNReal.ofReal (z ^ 2) := by
        refine le_trans (le_of_eq ?_) hb
        refine lintegral_congr fun y => ?_
        rw [ENNReal.ofReal_pow (norm_nonneg _)]
      have hk2 : ENNReal.ofReal ((supBoundFactor w₀ / Real.sqrt w₀ * z) ^ 2) * ENNReal.ofReal w₀ =
          ENNReal.ofReal (supBoundFactor w₀ ^ 2) * ENNReal.ofReal (z ^ 2) := by
        rw [← ENNReal.ofReal_mul (sq_nonneg _), ← ENNReal.ofReal_mul (sq_nonneg _),
          div_sqrt_mul_sq_mul_self hw]
      calc (∫⁻ y, ENNReal.ofReal (‖G σ y (v σ y)‖ * ‖ζ σ y‖)) ^ 2
            ≤ (∫⁻ y, ENNReal.ofReal (‖G σ y‖ * ‖v σ y‖) * ENNReal.ofReal ‖ζ σ y‖) ^ 2 := by
              gcongr with y
              rw [← ENNReal.ofReal_mul (by positivity)]
              refine ENNReal.ofReal_le_ofReal ?_
              exact mul_le_mul_of_nonneg_right ((G σ y).le_opNorm _) (norm_nonneg _)
        _ ≤ (∫⁻ y, ENNReal.ofReal (‖G σ y‖ * ‖v σ y‖) ^ 2) * (∫⁻ y, ENNReal.ofReal ‖ζ σ y‖ ^ 2) :=
              hcs
        _ ≤ X * ENNReal.ofReal (supBoundFactor w₀ ^ 2 * E) * ENNReal.ofReal (z ^ 2) := by
              gcongr
        _ = ENNReal.ofReal (supBoundFactor w₀ ^ 2) * ENNReal.ofReal (z ^ 2) * X * ENNReal.ofReal E := by
              rw [ENNReal.ofReal_mul (sq_nonneg _)]
              ring
        _ = ENNReal.ofReal ((supBoundFactor w₀ / Real.sqrt w₀ * z) ^ 2) * (ENNReal.ofReal w₀ * X) *
              ENNReal.ofReal E := by
              rw [← hk2]
              ring
        _ ≤ ENNReal.ofReal ((supBoundFactor w₀ / Real.sqrt w₀ * z) ^ 2) * Y * Y := by
              gcongr
        _ = (ENNReal.ofReal (supBoundFactor w₀ / Real.sqrt w₀ * z) * Y) ^ 2 := by
              rw [ENNReal.ofReal_pow hcn]
              ring
    | true =>
      have hk : adjointQuadCoeff w₀ true = 2 / Real.sqrt 3 / w₀ := rfl
      rw [hk]
      have hcn : 0 ≤ 2 / Real.sqrt 3 / w₀ * z := by positivity
      have hb : (∫⁻ y, ENNReal.ofReal (‖ζ σ y‖ ^ 3)) ≤ ENNReal.ofReal (z ^ 3) := by
        have h := hsize σ
        simpa [AdjointSizeBound] using h
      obtain ⟨hwg, _, h6, hGf, _⟩ := hσ
      set X : ℝ≥0∞ := ∫⁻ y, ENNReal.ofReal (matSq (G σ y)) with hXdef
      set Y : ℝ≥0∞ := ∫⁻ y, ENNReal.ofReal (‖secondDerivTrace (H σ y)‖ ^ 2 + w₀ * matSq (G σ y))
        with hYdef
      have hc4 := h4 (v σ) (G σ) (fun y => ‖ζ σ y‖) hwg h6 hGf hζm.norm
      have hpow : (∫⁻ y, ENNReal.ofReal (|‖ζ σ y‖| ^ 3)) ^ ((2 : ℝ) / 3) ≤
          ENNReal.ofReal (z ^ 2) := by
        simp_rw [abs_norm]
        rw [← ofReal_cube_rpow_two_thirds hz]
        exact ENNReal.rpow_le_rpow hb (by norm_num)
      have hmF : AEMeasurable (fun y => ENNReal.ofReal ‖G σ y‖) volume :=
        hGm.norm.aemeasurable.ennreal_ofReal
      have hmZ : AEMeasurable (fun y => ENNReal.ofReal (‖ζ σ y‖ * ‖v σ y‖)) volume :=
        (hζm.norm.mul hvm.norm).aemeasurable.ennreal_ofReal
      have hcs := SobolevSpace.Inequalities.lintegral_mul_sq_le hmF hmZ
      have hF2 : (∫⁻ y, ENNReal.ofReal ‖G σ y‖ ^ 2) ≤ X := by
        refine le_trans (le_of_eq ?_) hGX
        refine lintegral_congr fun y => ?_
        rw [ENNReal.ofReal_pow (norm_nonneg _)]
      have hZ2 : (∫⁻ y, ENNReal.ofReal (‖ζ σ y‖ * ‖v σ y‖) ^ 2) ≤
          ENNReal.ofReal (4 / 3) * ENNReal.ofReal (z ^ 2) * X := by
        calc (∫⁻ y, ENNReal.ofReal (‖ζ σ y‖ * ‖v σ y‖) ^ 2)
              = ∫⁻ y, ENNReal.ofReal ((fun y => ‖ζ σ y‖) y ^ 2 * ‖v σ y‖ ^ 2) := by
                refine lintegral_congr fun y => ?_
                rw [← ENNReal.ofReal_pow (by positivity), mul_pow]
          _ ≤ ENNReal.ofReal (4 / 3) * (∫⁻ y, ENNReal.ofReal (|‖ζ σ y‖| ^ 3)) ^ ((2 : ℝ) / 3) *
                (∫⁻ y, ENNReal.ofReal (matSq (G σ y))) := hc4
          _ ≤ ENNReal.ofReal (4 / 3) * ENNReal.ofReal (z ^ 2) * X := by gcongr
      have hk2 : ENNReal.ofReal ((2 / Real.sqrt 3 / w₀ * z) ^ 2) * ENNReal.ofReal w₀ *
          ENNReal.ofReal w₀ = ENNReal.ofReal (4 / 3) * ENNReal.ofReal (z ^ 2) := by
        rw [← ENNReal.ofReal_mul (sq_nonneg _), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by norm_num), two_div_sqrt_three_div_mul_sq hw]
      calc (∫⁻ y, ENNReal.ofReal (‖G σ y (v σ y)‖ * ‖ζ σ y‖)) ^ 2
            ≤ (∫⁻ y, ENNReal.ofReal ‖G σ y‖ * ENNReal.ofReal (‖ζ σ y‖ * ‖v σ y‖)) ^ 2 := by
              gcongr with y
              rw [← ENNReal.ofReal_mul (norm_nonneg _)]
              refine ENNReal.ofReal_le_ofReal ?_
              calc ‖G σ y (v σ y)‖ * ‖ζ σ y‖ ≤ ‖G σ y‖ * ‖v σ y‖ * ‖ζ σ y‖ :=
                    mul_le_mul_of_nonneg_right ((G σ y).le_opNorm _) (norm_nonneg _)
                _ = ‖G σ y‖ * (‖ζ σ y‖ * ‖v σ y‖) := by ring
        _ ≤ (∫⁻ y, ENNReal.ofReal ‖G σ y‖ ^ 2) *
              (∫⁻ y, ENNReal.ofReal (‖ζ σ y‖ * ‖v σ y‖) ^ 2) := hcs
        _ ≤ X * (ENNReal.ofReal (4 / 3) * ENNReal.ofReal (z ^ 2) * X) := by gcongr
        _ = ENNReal.ofReal ((2 / Real.sqrt 3 / w₀ * z) ^ 2) * (ENNReal.ofReal w₀ * X) *
              (ENNReal.ofReal w₀ * X) := by
              rw [← hk2]
              ring
        _ ≤ ENNReal.ofReal ((2 / Real.sqrt 3 / w₀ * z) ^ 2) * Y * Y := by gcongr
        _ = (ENNReal.ofReal (2 / Real.sqrt 3 / w₀ * z) * Y) ^ 2 := by
              rw [ENNReal.ofReal_pow hcn]
              ring
  have hEq : ENNReal.ofReal (adjointQuadCoeff w₀ cubic * z * weightedEnergy (fun _ => w₀) G H) =
      ENNReal.ofReal (adjointQuadCoeff w₀ cubic * z) *
        periodLIntegral (fun σ y => ‖secondDerivTrace (H σ y)‖ ^ 2 + w₀ * matSq (G σ y)) := by
    rw [ENNReal.ofReal_mul hc]
    congr 1
    exact ENNReal.ofReal_toReal hfin.ne
  rw [hEq]
  exact h5.2.2.2 _ _ _ hc key

end CertReduction

end Breakdown
