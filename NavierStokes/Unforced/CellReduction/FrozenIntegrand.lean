/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import Mathlib
public import NavierStokes.Unforced.CellReduction.MatrixFacts
public import PDE.Analysis.Scalar.Inequalities

/-!
# The two convection integrands of the frozen form are integrable

The frozen form contains `∫ ⟨(∇w) W, -Δw⟩` and `∫ ⟨(∇W) w, -Δw⟩` for a profile field `w` and a
profile `W`, and these integrals must exist before they can be split or bounded.
`Breakdown.CertReduction.frozenIntegrand` (`FrozenIntegrandHolds`) shows that both integrands are
integrable on `ℝ³` for a `C¹` field `W` with `‖W‖ ≤ C/(1 + ‖y‖)` and `‖∇W‖ ≤ C/(1 + ‖y‖)²`.
`NavierStokes.Unforced.CellReduction.ReductionClosed` passes it to
`Breakdown.CertReduction.formShiftBridge_of` and `Breakdown.CertReduction.frozenFormBridge_of`.

## Motivation

The frozen form contains `∫ ⟨(∇w) W, -Δw⟩` and `∫ ⟨(∇W) w, -Δw⟩` for a profile field `w` and
a profile `W`. Before these integrals can be split or bounded, they must exist. This module
proves that both integrands are integrable when `W` decays like `1/(1 + |y|)` and `∇W` like
`1/(1 + |y|)²`. It serves the cell chain, in the clauses `form_shift` and `frozen_form` of the
step from a cell system to an extended certificate (question `unforced`).

## The idea

Since `|W| ≤ C`, pointwise `|(∇w) W| |Δw| ≤ C (|∇w|² + |Δw|²)`, and both terms on the right
are integrable for a profile field. For the second integrand,
`|∇W| |w| |Δw| ≤ C² ((1 + |y|)^(-6) + |w|⁶) + |Δw|²`; here `(1 + |y|)^(-6)` is integrable on
`ℝ³` and `w` is in `L⁶`.

## Main results

* **general lemma** `Breakdown.CertReduction.frozenIntegrand`: `FrozenIntegrandHolds`. For a `C¹`
  field `W` with `|W| ≤ C/(1 + |y|)` and `|∇W| ≤ C/(1 + |y|)²` and a profile field `(w, G, H)`, the
  functions `⟨G W, -trace H⟩` and `⟨(∇W) w, -trace H⟩` are integrable on `ℝ³`.
* **general lemma** `Breakdown.CertReduction.Internal.decay_cube`:
  `(((1 + |y|)²)⁻¹)³ = (1 + |y|)^(-6)`.

and 3 further lemmas.

## Relations

`Breakdown.CertReduction.FrozenIntegrandHolds` is defined in
`NavierStokes.Unforced.CellReduction.ReductionStatements`; the module imports
`NavierStokes.Unforced.CellReduction.MatrixFacts`.
`NavierStokes.Unforced.CellReduction.ReductionClosed` passes the result to
`Breakdown.CertReduction.formShiftBridge_of` and `Breakdown.CertReduction.frozenFormBridge_of`.

The module uses the shared lemma `Breakdown.integrable_of_lintegral_lt` of
`NavierStokes.Unforced.Space.Measure`.

The module uses the shared lemmas `PDE.Analysis.frozen_first_pointwise` and
`PDE.Analysis.mul_mul_le_sq_mul_add_sq` of `PDE.Analysis.Scalar.Inequalities`.

## What stays open

Nothing: the lemma is proved in full generality as stated.
-/

open PDE.Analysis

@[expose] public section

open scoped ContDiff ENNReal
open MeasureTheory

noncomputable section

namespace Breakdown

namespace CertReduction

namespace Internal

/-- `(((1 + |y|)²)⁻¹)³ = (1 + |y|)^(-6)`. -/
theorem decay_cube (y : Space) :
    (((1 + ‖y‖) ^ 2)⁻¹) ^ 3 = (1 + ‖y‖) ^ (-(6 : ℝ)) := by
  have hx : 0 ≤ 1 + ‖y‖ := by positivity
  rw [Real.rpow_neg hx, inv_pow, ← pow_mul]
  norm_num

end Internal

/-- The functions `⟨G W, -trace H⟩` and `⟨(∇W) w, -trace H⟩` are integrable on `ℝ³` for a profile
field `(w, G, H)` and a `C¹` field `W` that decays. The decay is `|W| ≤ C/(1 + |y|)` and
`|∇W| ≤ C/(1 + |y|)²`, and a profile field is `IsProfileField Γ w G H`. This is the proposition
`FrozenIntegrandHolds`. -/
theorem frozenIntegrand : FrozenIntegrandHolds := by
  intro Γ C W w G H hW hWb hdWb hP
  have hGm : AEStronglyMeasurable G volume := hP.weak_gradient.2.1.aestronglyMeasurable
  have hwm : AEStronglyMeasurable w volume := hP.weak_gradient.1.aestronglyMeasurable
  have hTm : AEStronglyMeasurable (fun y => secondDerivTrace (H y)) volume :=
    formShift_trace_measurable (fun j => (hP.weak_secondDeriv j).2.1.aestronglyMeasurable)
  have hWc : Continuous W := hW.continuous
  have hdWc : Continuous (fun y => fderiv ℝ W y) := hW.continuous_fderiv (by simp)
  have hC : 0 ≤ C := by
    have h := hWb 0
    rw [norm_zero, add_zero, div_one] at h
    exact (norm_nonneg _).trans h
  have hF : Integrable (fun y => matSq (G y)) :=
    integrable_of_lintegral_lt
      (continuous_matNorm.comp_aestronglyMeasurable hGm)
      (fun y => matSq_nonneg _) hP.gradient_finite
  have hT : Integrable (fun y => ‖secondDerivTrace (H y)‖ ^ 2) :=
    integrable_of_lintegral_lt (hTm.norm.pow 2) (fun y => sq_nonneg _)
      hP.sumSecondPartials_finite
  have hS : Integrable (fun y => ‖w y‖ ^ 6) :=
    integrable_of_lintegral_lt (hwm.norm.pow 6) (fun y => by positivity) hP.sixth_power
  have hD : Integrable (fun y : Space => (1 + ‖y‖) ^ (-(6 : ℝ))) :=
    integrable_one_add_norm (by simp only [finrank_euclideanSpace_fin, Nat.cast_ofNat]; norm_num)
  constructor
  · have hB : Integrable (fun y => C * (matSq (G y) + ‖secondDerivTrace (H y)‖ ^ 2)) :=
      (hF.add hT).const_mul C
    refine hB.mono' ((aesm_apply hGm hWc.aestronglyMeasurable).inner
      hTm.neg) (ae_of_all _ fun y => ?_)
    rw [Real.norm_eq_abs]
    have h1 := abs_real_inner_le_norm (G y (W y)) (-secondDerivTrace (H y))
    rw [norm_neg] at h1
    have h2 : ‖G y (W y)‖ ≤ ‖G y‖ * ‖W y‖ := (G y).le_opNorm _
    have h3 : ‖W y‖ ≤ C := (hWb y).trans (div_le_self hC (by linarith [norm_nonneg y]))
    have h5 := frozen_first_pointwise ‖G y‖ ‖W y‖ ‖secondDerivTrace (H y)‖ (matSq (G y)) C
      (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) h3 (operatorSquareBound (G y))
    calc |inner ℝ (G y (W y)) (-secondDerivTrace (H y))|
        ≤ ‖G y (W y)‖ * ‖secondDerivTrace (H y)‖ := h1
      _ ≤ ‖G y‖ * ‖W y‖ * ‖secondDerivTrace (H y)‖ :=
          mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
      _ ≤ C * (matSq (G y) + ‖secondDerivTrace (H y)‖ ^ 2) := h5
  · have hB : Integrable (fun y => C ^ 2 * ((1 + ‖y‖) ^ (-(6 : ℝ)) + ‖w y‖ ^ 6)
        + ‖secondDerivTrace (H y)‖ ^ 2) :=
      ((hD.add hS).const_mul (C ^ 2)).add hT
    refine hB.mono' ((aesm_apply hdWc.aestronglyMeasurable hwm).inner
      hTm.neg) (ae_of_all _ fun y => ?_)
    rw [Real.norm_eq_abs]
    have h1 := abs_real_inner_le_norm (fderiv ℝ W y (w y)) (-secondDerivTrace (H y))
    rw [norm_neg] at h1
    have h2 : ‖fderiv ℝ W y (w y)‖ ≤ ‖fderiv ℝ W y‖ * ‖w y‖ := (fderiv ℝ W y).le_opNorm _
    have ha : 0 ≤ ((1 + ‖y‖) ^ 2)⁻¹ := by positivity
    have hda : ‖fderiv ℝ W y‖ ≤ C * ((1 + ‖y‖) ^ 2)⁻¹ := by
      rw [← div_eq_mul_inv]
      exact hdWb y
    have h5 := mul_mul_le_sq_mul_add_sq ‖fderiv ℝ W y‖ ‖w y‖ ‖secondDerivTrace (H y)‖
      ((1 + ‖y‖) ^ 2)⁻¹ C (norm_nonneg _) (norm_nonneg _) ha hda
    rw [Internal.decay_cube] at h5
    calc |inner ℝ (fderiv ℝ W y (w y)) (-secondDerivTrace (H y))|
        ≤ ‖fderiv ℝ W y (w y)‖ * ‖secondDerivTrace (H y)‖ := h1
      _ ≤ ‖fderiv ℝ W y‖ * ‖w y‖ * ‖secondDerivTrace (H y)‖ :=
          mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
      _ ≤ C ^ 2 * ((1 + ‖y‖) ^ (-(6 : ℝ)) + ‖w y‖ ^ 6) + ‖secondDerivTrace (H y)‖ ^ 2 := h5

end CertReduction

end Breakdown
