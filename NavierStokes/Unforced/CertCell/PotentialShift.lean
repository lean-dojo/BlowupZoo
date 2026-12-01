/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.CertCell.BridgeTraceStatements

/-!
# A potential minus a constant is a potential of the same field

If `q` is a potential of a field `Q`, then `q - C` is again a potential of `Q` for every real `C`.
`Breakdown.CertCell.SideTrace.potentialShift` proves this statement, `PotentialShiftHolds`. In the
weak identity the constant contributes `C ∫ ∂_j φ`, which vanishes by
`Breakdown.CertCell.SideTrace.Internal.integral_directionalDeriv_eq_zero`.
`Breakdown.CertCell.planeTraceFacts_closed` uses the theorem, for the potential of a pressure
gradient normalized by a gauge.

## Motivation

The data of a cell use the potential of the pressure gradient normalized by a gauge, that
is, the chosen potential minus a constant. To apply the lemmas on potentials to the
normalized function one needs that it is again a potential. This module proves it. It
serves the match between the data of the cells and the pressure in the cell layer
(question `unforced`).

## The idea

Let `q` be a potential of `Q` and `C` a real number. `q - C` is measurable. Its square is
`q² - 2Cq + C²`, which is integrable on compact sets because `q` is locally integrable. In
the weak identity the constant contributes `C ∫ ∂_j φ`, and the integral of a directional
derivative of a test function over space is zero.

## Main results

* **general lemma** `Breakdown.CertCell.SideTrace.potentialShift`: the proposition
  `PotentialShiftHolds`: if `q` is a potential of `Q` (`IsPotentialOf`), so is `q - C` for
  every real `C`.
* **general lemma** `Breakdown.CertCell.SideTrace.Internal.integral_directionalDeriv_eq_zero`: for a
  smooth `φ` with compact support on space and a vector `v`, `∫ ∂_v φ = 0`.

## Relations

The statement is defined in `NavierStokes.Unforced.CertCell.BridgeTraceStatements`. The result
is used in `NavierStokes.Unforced.CertCell.CellLayerClosed`.

The module uses the shared lemmas `Breakdown.SteadyCert.loc_int` of
`NavierStokes.Unforced.FracCert.DefsLemmas`.

## What stays open

Nothing: the lemma holds for all fields, potentials and constants.
-/

@[expose] public section

open scoped ContDiff
open MeasureTheory

noncomputable section

namespace Breakdown

namespace CertCell

namespace SideTrace

open SteadyCert CellCert.CellFormula

namespace Internal

/-- For a smooth `φ` with compact support on space and a vector `v`, `∫ ∂_v φ = 0`. -/
theorem integral_directionalDeriv_eq_zero (φ : Space → ℝ) (hφ : IsTestScalar φ) (v : Space) :
    (∫ y, fderiv ℝ φ y v) = 0 := by
  have hdiff : Differentiable ℝ φ := hφ.1.differentiable (by simp)
  have hdcont : Continuous (fun y => fderiv ℝ φ y v) :=
    (hφ.1.continuous_fderiv (by simp)).clm_apply continuous_const
  have hdsupp : HasCompactSupport (fun y => fderiv ℝ φ y v) :=
    hφ.2.fderiv_apply (𝕜 := ℝ) v
  have hdint : Integrable (fun y => fderiv ℝ φ y v) volume :=
    hdcont.integrable_of_hasCompactSupport hdsupp
  have hφint : Integrable φ volume := hφ.1.continuous.integrable_of_hasCompactSupport hφ.2
  have key := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
    (f := fun _ : Space => (1 : ℝ)) (g := φ) (v := v)
    (by simp) (by simpa using hdint) (by simpa using hφint)
    (fun x _ => differentiableAt_const _) (fun x _ => hdiff x)
  simpa using key

end Internal

/-- The proposition `PotentialShiftHolds`: if `q` is a potential of `Q` (`IsPotentialOf`), so is
`q - C` for every real `C`. -/
theorem potentialShift : PotentialShiftHolds := by
  intro Q q C hq
  obtain ⟨hm, hsq, hw⟩ := hq
  have hloc := SteadyCert.loc_int hm hsq
  refine ⟨hm.sub aestronglyMeasurable_const, ?_, ?_⟩
  · intro K hK
    have hqK : IntegrableOn q K volume := hloc.integrableOn_isCompact hK
    have h1 : IntegrableOn (fun _ : Space => (1 : ℝ)) K volume :=
      (continuous_const.locallyIntegrable (μ := volume)).integrableOn_isCompact hK
    have hexp : (fun y => (q y - C) ^ 2) = fun y => q y ^ 2 - 2 * C * q y + C ^ 2 * 1 := by
      funext y
      ring
    rw [hexp]
    exact ((hsq K hK).sub (hqK.const_mul (2 * C))).add (h1.const_mul (C ^ 2))
  · intro φ hφ j
    have hdcont : Continuous (fun y => fderiv ℝ φ y (unitVector j)) :=
      (hφ.1.continuous_fderiv (by simp)).clm_apply continuous_const
    have hdsupp : HasCompactSupport (fun y => fderiv ℝ φ y (unitVector j)) :=
      hφ.2.fderiv_apply (𝕜 := ℝ) (unitVector j)
    have hdint : Integrable (fun y => fderiv ℝ φ y (unitVector j)) volume :=
      hdcont.integrable_of_hasCompactSupport hdsupp
    have hint : Integrable (fun y => fderiv ℝ φ y (unitVector j) * q y) volume :=
      hloc.integrable_smul_left_of_hasCompactSupport hdcont hdsupp
    have hsplit : (fun y => fderiv ℝ φ y (unitVector j) * (q y - C)) =
        fun y => fderiv ℝ φ y (unitVector j) * q y - C * fderiv ℝ φ y (unitVector j) := by
      funext y
      ring
    show (∫ y, fderiv ℝ φ y (unitVector j) * (q y - C)) = -∫ y, φ y * inner ℝ (Q y) (unitVector j)
    rw [hsplit, integral_sub hint (hdint.const_mul C), integral_const_mul,
      Internal.integral_directionalDeriv_eq_zero φ hφ (unitVector j), mul_zero, sub_zero]
    exact hw φ hφ j

end SideTrace

end CertCell

end Breakdown
