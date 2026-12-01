/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.CellReduction.InstanceStatements
public import NavierStokes.Unforced.CellReduction.PotGenerator
public import NavierStokes.Unforced.CertCell.CellLayerClosed

/-!
# The adjoint fields of a cell system are adjoint fields with curl potentials

The adjoint fields of a cell system are shape fields, and the adjoint defect needs them in the class
`IsAdjointField`, with a curl potential.
`Breakdown.CellReduction.Instantiation.adjointField_holds_of` derives this with the rates `3` and
`2` (`AdjointFieldHolds`), for data with `IsAdjointShapeEntry`, from three propositions: decay of
shape fields, a curl potential, and weak divergence.
`NavierStokes.Unforced.CellReduction.CellLayerBreakdownClosed` applies it to their proofs and passes
the result to `Breakdown.CellReduction.Instantiation.adjointStructure_holds_of`.

## Motivation

In a cell system the adjoint fields are given by shape data: finite sums of terms with a
phase, a chart in the radius and spline amplitudes. The adjoint defect needs them in the class
`IsAdjointField` with the rate `3`, with a curl potential of the rate `2`, and divergence free
in the weak sense. This module derives these facts from the decay, the potential and the
regularity of shape fields. It serves the cell chain, in the step from a cell system to an
extended certificate (question `unforced`).

## The idea

An adjoint shape entry asks that every amplitude of the adjoint fields has a high order of at
least three. The decay statement then gives `|ζ|, |∂σζ| ≤ C/(1 + |y|)³`,
`|∇ζ| ≤ C/(1 + |y|)⁴`, and the bound `C/(1 + |y|)⁵` for the second derivative field. The
potential statement gives a `C¹`, time periodic `A` with `curl A = ζ`,
`|A|, |∂σA| ≤ C/(1 + |y|)²` and `|∇A| ≤ C/(1 + |y|)³`. Smoothness, periodicity and zero
divergence come from the closed parts of the shape calculus. Almost everywhere the classical
second derivative of a shape field is the second derivative field of the shape data, which is
its weak second derivative. A `C¹` field with zero divergence is divergence free in the weak
sense.

## Main results

* **all** `Breakdown.CellReduction.Instantiation.adjointField_holds_of`: the propositions
  `FieldDecayOrderHolds`, `FieldPotentialHolds` and `ClassicalDivergenceWeakHolds` imply
  `AdjointFieldHolds`. That is: for cell layer data `D` and an adjoint shape entry `Z` with
  `IsAdjointShapeEntry D Z`, each adjoint field of `D.cert` on the adjoint set is divergence
  free in the weak sense at every time, and there are `A` and `C` such that for every
  parameter the field is an adjoint field with the constants `C`, `3` and `A` is a curl
  potential of it with the constants `C`, `2`.
* **all** `Breakdown.CellReduction.Instantiation.secondDerivAgree_from_keys`:
  `SecondDerivAgreeHolds`. For valid shape parameters and field data and every time, for
  almost every `y` the gradient of the shape field is differentiable at `y` and its derivative
  is `shapeHess`.
* **general lemma** `Breakdown.CellReduction.Instantiation.Internal.le_div_rpow_of_pow`,
  `Breakdown.CellReduction.Instantiation.Internal.le_div_pow_of_le_exp`: a decay bound with a
  natural exponent gives the bound with a larger constant and the same real exponent, and the
  bound with every smaller natural exponent.

## Relations

The propositions are defined in `NavierStokes.Unforced.CellReduction.InstanceStatements`.
`Breakdown.CellReduction.Instantiation.fieldDecayOrder_holds`,
`Breakdown.CellReduction.Instantiation.fieldPotential_holds` and
`Breakdown.CellReduction.Instantiation.classicalDivergenceWeak_holds` prove the three
hypotheses. The closed parts of the shape calculus are
`Breakdown.CertCell.GivenShape.shapeParts_closed`.
`Breakdown.CellReduction.Instantiation.adjointStructure_holds_of` takes the conclusion as a
hypothesis.

## What stays open

Nothing beyond the hypothesis `IsAdjointShapeEntry`: that the adjoint fields of the
certificate are the shape fields of valid data with high order at least three is a condition
of a cell system.
-/

@[expose] public section

open scoped ContDiff ENNReal
open MeasureTheory

noncomputable section

namespace Breakdown

namespace CellReduction

namespace Instantiation

open CertCell CertCell.GivenShape AdjointDefect

namespace Internal

theorem le_div_rpow_of_pow {a C C' e : ℝ} {n : ℕ} (y : Space) (h : a ≤ C / (1 + ‖y‖) ^ n)
    (hC : C ≤ C') (he : (n : ℝ) = e) : a ≤ C' / (1 + ‖y‖) ^ e := by
  rw [← he, Real.rpow_natCast]
  exact h.trans (div_le_div_of_nonneg_right hC (by positivity))

theorem le_div_pow_of_le_exp {a C : ℝ} {m n : ℕ} (y : Space) (hC : 0 ≤ C) (hmn : m ≤ n)
    (h : a ≤ C / (1 + ‖y‖) ^ n) : a ≤ C / (1 + ‖y‖) ^ m :=
  h.trans (div_le_div_of_nonneg_left hC (by positivity)
    (pow_le_pow_right₀ (le_add_of_nonneg_right (norm_nonneg y)) hmn))

end Internal

/-- The proposition `SecondDerivAgreeHolds`. For valid shape parameters `P` and field data `D` and
every time `σ`, for almost every `y` the gradient of `shapeInfoField P D σ` is differentiable at `y`
and its derivative there is `shapeHess P D σ y`. -/
theorem secondDerivAgree_from_keys : SecondDerivAgreeHolds := fun P D hP hD σ =>
  PotentialShape.Internal.secondDeriv_ae_eq_givenSecond P D σ
    (PotentialShape.Internal.keysSmooth_of_data P D σ hP hD)

/-- The propositions `FieldDecayOrderHolds`, `FieldPotentialHolds` and
`ClassicalDivergenceWeakHolds` imply `AdjointFieldHolds`. That is: for cell layer data `D` and an
adjoint shape entry `Z` with `IsAdjointShapeEntry D Z`, each adjoint field of `D.cert` on the
adjoint set is divergence free in the weak sense at every time, and there are `A` and `C` such that
for every parameter the field is an adjoint field with the constants `C`, `3` and `A` is a curl
potential of it with the constants `C`, `2`. -/
theorem adjointField_holds_of (hdec : FieldDecayOrderHolds) (hpot : FieldPotentialHolds)
    (hdiv : ClassicalDivergenceWeakHolds) : AdjointFieldHolds := by
  intro k _ nE nM D Z hZ
  refine ⟨?_, ?_⟩
  · intro j hj q σ φ hφ
    rw [hZ.adjoint_eq j hj q]
    have hF := (shapeParts_closed.field_smooth Z.params (Z.field j) hZ.params_valid (hZ.field_valid j hj)).1
    exact hdiv _ (hF.comp (contDiff_const.prodMk contDiff_id))
      (shapeParts_closed.field_divergence Z.params (Z.field j) hZ.params_valid (hZ.field_valid j hj) σ) φ hφ
  · intro j hj
    have hP := hZ.params_valid
    have hD := hZ.field_valid j hj
    have hhigh := hZ.highOrder_ge j hj
    obtain ⟨C₁, hB⟩ := hdec Z.params (Z.field j) 3 hP hD hhigh
    obtain ⟨A, C₂, hAs, hAp, hAc, hAd⟩ := hpot Z.params (Z.field j) hP hD hhigh
    have hC₁ : 0 ≤ C₁ := by
      have h := (hB 0 0).1
      rw [norm_zero, add_zero, one_pow, div_one] at h
      exact (norm_nonneg _).trans h
    have hsm := shapeParts_closed.field_smooth Z.params (Z.field j) hP hD
    have hae := fun σ => secondDerivAgree_from_keys Z.params (Z.field j) hP hD σ
    refine ⟨A, max C₁ C₂, fun q => ?_, fun q => ?_⟩
    · rw [hZ.adjoint_eq j hj q]
      refine
        { rate_gt := by norm_num
          smooth := hsm.1
          periodic := hsm.2.1
          divergence_free := shapeParts_closed.field_divergence Z.params (Z.field j) hP hD
          second_weak := fun σ i => ?_
          decay := fun σ y => ⟨?_, ?_, ?_⟩
          second_decay := fun σ => ?_
          second_differentiable := fun σ => ?_ }
      · refine weakGradient_congr_ae
          (shapeParts_closed.field_weak_hessian Z.params (Z.field j) hP hD σ i) ?_
        filter_upwards [hae σ] with y hy
        rw [hy.2]
      · exact Internal.le_div_rpow_of_pow y (hB σ y).1 (le_max_left _ _) (by norm_num)
      · exact Internal.le_div_rpow_of_pow y (hB σ y).2.1 (le_max_left _ _) (by norm_num)
      · exact Internal.le_div_rpow_of_pow y (hB σ y).2.2.1 (le_max_left _ _) (by norm_num)
      · filter_upwards [hae σ] with y hy
        rw [hy.2]
        exact Internal.le_div_rpow_of_pow y
          (Internal.le_div_pow_of_le_exp (m := 3) y hC₁ (by norm_num) (hB σ y).2.2.2)
          (le_max_left _ _) (by norm_num)
      · filter_upwards [hae σ] with y hy
        exact hy.1
    · rw [hZ.adjoint_eq j hj q]
      refine
        { rate_gt := by norm_num
          smooth := hAs
          periodic := hAp
          curl_eq := hAc
          decay := fun σ y => ⟨?_, ?_, ?_⟩ }
      · exact Internal.le_div_rpow_of_pow y (hAd σ y).1 (le_max_right _ _) (by norm_num)
      · exact Internal.le_div_rpow_of_pow y (hAd σ y).2.1 (le_max_right _ _) (by norm_num)
      · exact Internal.le_div_rpow_of_pow y (hAd σ y).2.2 (le_max_right _ _) (by norm_num)

end Instantiation

end CellReduction

end Breakdown
