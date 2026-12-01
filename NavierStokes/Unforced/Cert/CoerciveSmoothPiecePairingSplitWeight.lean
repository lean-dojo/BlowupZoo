/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Cert.CoercivePairingSplit
public import NavierStokes.Unforced.Cert.CoercivePerturbationFactsProof

/-!
# The field `v/(1 + |y|)` of a smooth perturbation, and bounds of the curl by the gradient

A perturbation `v` need not be square integrable, but `v/(1 + |y|)` is, so the pairings of the
velocity modes are written with this field and a weight multiplied by `1 + |y|`.
`Breakdown.Coercive.Internal.SmoothWeightSplit.scaledField_square` shows that for a smooth
perturbation `scaledField v` is measurable, time periodic and square integrable over a period.
`Breakdown.Coercive.Internal.SmoothWeightSplit.curl_square_of_fderiv` gives the same for `curl X`
when `X` is `C¹` and time periodic with square integrable gradient, and
`NavierStokes.Unforced.Cert.CoerciveSmoothPiecePairingSplit` uses both.

## Motivation

A perturbation `v` need not be square integrable, but `v/(1 + |y|)` is. The pairings of the
velocity modes are therefore written with this field and a weight multiplied by `1 + |y|`.
This module defines the field, computes its modes, and bounds curls by gradients so that the
curl of a field with square integrable gradient is square integrable. It serves the coercive
theorems (chains coercive and cell; question `unforced`).

## The idea

The factor `1/(1 + |y|)` is invariant under the rotations about the axis and does not depend
on time. So it passes through the average that defines a mode: the mode of `v/(1 + |y|)` is
the mode of `v` divided by `1 + |y|`. For a smooth perturbation the field is continuous, time
periodic and square integrable over a period, by the definition of the class. The curl is a
sum of 27 terms with coefficients of absolute value at most one, so `|curlVec G| ≤ 27 ‖G‖`
and `|curlVec G|² ≤ 2187 matSq G`. A weight `f ≥ 0` with `f ≤ B` and `|y|² f ≤ B` satisfies
`(1 + |y|) f ≤ 2B`.

## Main results

* **general lemma** `Breakdown.modeVel_scaledField` (in
  `NavierStokes.Unforced.Cert.CoerciveStatementLemmas`),
  `Breakdown.Coercive.Internal.SmoothWeightSplit.modeVel_eq_scaled`: the mode of `scaledField v` is
  the mode of `v` divided by `1 + |y|`, and conversely.
* **all** `Breakdown.Coercive.Internal.SmoothWeightSplit.scaledField_square`,
  `Breakdown.Coercive.Internal.SmoothWeightSplit.perturbation_fderiv_sq`: for a smooth
  perturbation `v`, `scaledField v` is measurable, time periodic and square integrable over a
  period, and `∇v` is square integrable over a period.
* **general lemma** `Breakdown.Coercive.Internal.SmoothWeightSplit.curl_square_of_fderiv`: for a
  `C¹`, time periodic `X` with square integrable gradient, `curl X` is measurable, time periodic and
  square integrable over a period.
* **general lemma** `Breakdown.norm_curlVec_le` (in
  `NavierStokes.Unforced.Cert.CoerciveStatementLemmas`),
  `Breakdown.Coercive.Internal.SmoothWeightSplit.sq_norm_curlVec_le`, `Breakdown.matNorm_le` (in
  `NavierStokes.Unforced.Cert.StatementLemmas`), `Breakdown.abs_alternatingSymbol_le` (in
  `NavierStokes.Unforced.Cert.CoerciveStatementLemmas`): `‖curlVec G‖ ≤ 27 ‖G‖`, `‖curlVec G‖² ≤
  2187 matSq G`, `matSq G ≤ 3 ‖G‖²`, and the alternating symbol has absolute value at most one.
* **general lemma** `Breakdown.lt_top_of_le` (in `NavierStokes.Unforced.Cert.StatementLemmas`),
  `Breakdown.Coercive.Internal.SmoothWeightSplit.one_add_norm_mul_le`,
  `Breakdown.axialRot_smul_apply` (in `NavierStokes.Unforced.Cert.CoerciveStatementLemmas`): a
  function dominated by a constant times a function with finite integral over a period has a finite
  integral; the bound `(1 + |y|) f ≤ 2B`; the rotation commutes with multiplication by a real
  number.

The module has no further public declarations.

* **general lemma** `Breakdown.Coercive.Internal.SmoothWeightSplit.cdot_scaled`, in the last section
  of the file: basic facts that several modules use. Each has its own docstring.

## Relations

The module imports `NavierStokes.Unforced.Cert.CoercivePairingSplit` and
`NavierStokes.Unforced.Cert.CoercivePerturbationFactsProof`. The field and its lemmas are used
by `NavierStokes.Unforced.Cert.CoerciveSmoothPairingSplit`,
`NavierStokes.Unforced.Cert.CoerciveSmoothPiecePairingSplit`,
`NavierStokes.Unforced.Cert.CoerciveSmoothPieceMu`,
`NavierStokes.Unforced.Cert.CoerciveSmoothPieceMuReflect`,
`NavierStokes.Unforced.Cert.CoerciveSmoothPieceMuSumSecondPartials` and
`NavierStokes.Unforced.Cert.CoerciveSmoothPieceMuTransport`. The field
`Breakdown.scaledField` of
`NavierStokes.Unforced.Space.Coord` is the same field under another name.

The module uses the shared lemmas `Breakdown.scaledField` of `NavierStokes.Unforced.Space.Coord`.

## What stays open

Nothing: the lemmas are proved as stated.
-/

@[expose] public section

open scoped ContDiff ENNReal
open MeasureTheory

noncomputable section

namespace Breakdown

namespace Coercive

namespace Internal.SmoothWeightSplit

open ModeL2Internal (IsSquareField)

theorem modeVel_eq_scaled (v : ℝ → Space → Space) (ι : ℤ × ℤ) (σ : ℝ) (y : Space) (i : Fin 3) :
    modeVel ι v σ y i = ((1 + ‖y‖ : ℝ) : ℂ) * modeVel ι (scaledField v) σ y i := by
  have h : ((1 + ‖y‖ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by positivity)
  rw [modeVel_scaledField, ← mul_assoc, Complex.ofReal_inv, mul_inv_cancel₀ h, one_mul]

theorem scaledField_square {P : ℝ} {v : ℝ → Space → Space} (hv : IsSmoothPerturbation P v) :
    IsSquareField (scaledField v) := by
  have hc : Continuous (fun z : ℝ × Space => v z.1 z.2) := hv.smooth.continuous
  refine ⟨?_, ?_, ?_⟩
  · have hi : Continuous (fun z : ℝ × Space => (1 + ‖z.2‖)⁻¹) :=
      Continuous.inv₀ (by fun_prop) (fun z => by show (1 : ℝ) + ‖z.2‖ ≠ 0; positivity)
    exact (hi.smul hc).aestronglyMeasurable
  · intro σ y
    unfold scaledField
    rw [hv.periodic σ y]
  · refine lt_top_of_le zero_le_one (fun σ y => ?_) hv.weighted_finite
    unfold scaledField
    rw [norm_smul, mul_pow, Real.norm_eq_abs, abs_of_pos (by positivity : (0 : ℝ) < (1 + ‖y‖)⁻¹),
      inv_pow, one_mul, div_eq_inv_mul]

theorem perturbation_fderiv_sq {P : ℝ} {v : ℝ → Space → Space} (hv : IsSmoothPerturbation P v) :
    periodLIntegral (fun σ y => matSq (fderiv ℝ (v σ) y)) < ⊤ := by
  refine lt_top_of_le (by norm_num : (0 : ℝ) ≤ 3) (fun σ y => ?_)
    (hv.derivatives_finite 1 le_rfl)
  rw [norm_iteratedFDeriv_one]
  exact matNorm_le _

theorem sq_norm_curlVec_le (G : Space →L[ℝ] Space) : ‖curlVec G‖ ^ 2 ≤ 2187 * matSq G := by
  have h1 := norm_curlVec_le G
  have h2 := opNorm_sq_le_matSq G
  have h3 : ‖curlVec G‖ ^ 2 ≤ (27 * ‖G‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  nlinarith

/-- For a `C¹`, time periodic `X` with square integrable gradient, `curl X` is measurable, time
periodic and square integrable over a period. -/
theorem curl_square_of_fderiv {X : ℝ → Space → Space} (hX : ContDiff ℝ 1 (fun z : ℝ × Space => X z.1 z.2))
    (hXp : IsTimePeriodic X) (hX2 : periodLIntegral (fun σ y => matSq (fderiv ℝ (X σ) y)) < ⊤) :
    IsSquareField (fun σ y => curlVec (fderiv ℝ (X σ) y)) := by
  refine ⟨(continuous_curl hX).aestronglyMeasurable, fun σ y => ?_, ?_⟩
  · show curlVec (fderiv ℝ (X (σ + 1)) y) = curlVec (fderiv ℝ (X σ) y)
    rw [show X (σ + 1) = X σ from funext (hXp σ)]
  · exact lt_top_of_le (by norm_num : (0 : ℝ) ≤ 2187) (fun σ y => sq_norm_curlVec_le _) hX2

theorem one_add_norm_mul_le {f : Space → ℝ} {B : ℝ} (hf0 : ∀ y, 0 ≤ f y)
    (hB : ∀ y, f y ≤ B ∧ ‖y‖ ^ 2 * f y ≤ B) (y : Space) : (1 + ‖y‖) * f y ≤ 2 * B := by
  obtain ⟨h1, h2⟩ := hB y
  have h0 := hf0 y
  by_cases hy : ‖y‖ ≤ 1
  · nlinarith [norm_nonneg y]
  · have hy' : 1 < ‖y‖ := lt_of_not_ge hy
    nlinarith [norm_nonneg y]

end Internal.SmoothWeightSplit

end Coercive

end Breakdown

/-! ### Lemmas shared by several modules -/

namespace Breakdown.Coercive.Internal.SmoothWeightSplit

open MeasureTheory in
open scoped ContDiff ENNReal InnerProductSpace in
/-- For every field `v`, every `ι`, `σ`, `y` and every `Z : Fin 3 → ℂ`,
`cdot (modeVel ι v σ y) Z = (1 + ‖y‖) * cdot (modeVel ι (scaledField v) σ y) Z`, where
`scaledField v σ y = (1 + ‖y‖)⁻¹ • v σ y`. The rotation preserves `‖y‖`, so the factor
`(1 + ‖y‖)⁻¹` comes out of the mode. -/
theorem cdot_scaled (v : ℝ → Space → Space) (ι : ℤ × ℤ) (σ : ℝ) (y : Space) (Z : Fin 3 → ℂ) :
    cdot (modeVel ι v σ y) Z = ((1 + ‖y‖ : ℝ) : ℂ) * cdot (modeVel ι (scaledField v) σ y) Z := by
  unfold cdot
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [modeVel_eq_scaled v ι σ y i]; ring

end Breakdown.Coercive.Internal.SmoothWeightSplit
