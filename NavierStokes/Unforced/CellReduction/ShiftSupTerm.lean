/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.CellReduction.ReductionStatements
public import NavierStokes.Unforced.Cert.StatementLemmas
import PDE.Analysis.Scalar.Inequalities.Basic

/-!
# The form shift term of a bounded piece

For a profile field `(w, G, H)` and a field `δ` with `|δ| ≤ s` everywhere, `∫ |G δ| |tr H|` is at
most `s/(2√w₀)` times the stationary energy `∫ |tr H|² + w₀ ∫ matSq G`, for a constant weight
`w₀ > 0`. `Breakdown.CertReduction.shiftSupTerm_of` derives this proposition, `ShiftSupTermHolds`,
from `MatrixFactsHolds`. The proof integrates the pointwise inequality
`|G δ| |tr H| ≤ s/(2√w₀) · (|tr H|² + w₀ matSq G)`.
`NavierStokes.Unforced.CellReduction.ReductionClosed` passes it to
`Breakdown.CertReduction.formShiftBridge_of`.

## Motivation

The frozen form at the profile differs from the frozen form at the model also by terms
`∫ ⟨G δ, -tr H⟩`, where `δ` is a piece of the difference of the two profiles, bounded by a
number `s`. How large is the term against the stationary energy? This module gives the
estimate. It serves the bridge for the clause `form_shift` of the extended certificate in
the cell layer (question `unforced`).

## The idea

At each point `|G δ| ≤ ‖G‖ |δ| ≤ s √(matSq G)`, by the bound of the operator norm by the
column norms. With `a b ≤ (b² + w₀ a²)/(2√w₀)` for `a = √(matSq G)` and `b = |tr H|` this
gives `|G δ| |tr H| ≤ s/(2√w₀) · (|tr H|² + w₀ matSq G)`. The integral of the right side is
`s/(2√w₀)` times the stationary energy with the constant weight `w₀`.

## Main results

* **all** `Breakdown.CertReduction.shiftSupTerm_of`: from `MatrixFactsHolds`, the proposition
  `ShiftSupTermHolds`: for a profile field `(w, G, H)`, `w₀ > 0`, `s ≥ 0` and a field `δ` with
  `|δ| ≤ s` everywhere, `∫ |G δ| |tr H| ≤ s/(2√w₀) · stationaryEnergy`.
* **general lemma** `Breakdown.CertReduction.ShiftSupInternal.pointwise_le`: the pointwise
  inequality above, for a linear map `A`, vectors `x`, `t` with `|x| ≤ s`, given the operator bound.

There are 3 further lemmas (`matSq` is nonnegative and continuous; the trace of a second
derivative as a sum).

## Relations

The propositions are stated in `NavierStokes.Unforced.CellReduction.ReductionStatements`;
the matrix facts are proved in `NavierStokes.Unforced.CellReduction.MatrixFacts`.
`NavierStokes.Unforced.CellReduction.ReductionClosed` closes the statement as
`Breakdown.CertReduction.shiftSupTermHolds_proof` and passes it to
`Breakdown.CertReduction.formShiftBridge_of`.

The module uses the shared lemma `PDE.Analysis.mul_le_sq_add_mul_sq_div` of
`PDE.Analysis.Scalar.Inequalities.Basic`.

## What stays open

Nothing in the estimate: it is proved for every profile field and every bounded piece. That
the pieces of a cell system have such bounds is a condition of the cell system.
-/

open PDE.Analysis

@[expose] public section

open scoped ContDiff ENNReal
open MeasureTheory

noncomputable section

namespace Breakdown

namespace CertReduction

namespace ShiftSupInternal

theorem trace_eq (A : Space →L[ℝ] Space →L[ℝ] Space) :
    secondDerivTrace A = ∑ j : Fin 3, (A.flip (unitVector j)) (unitVector j) := by
  simp [secondDerivTrace, ContinuousLinearMap.flip_apply]

/-- If `OperatorSquareBoundHolds` holds, then `‖A x‖ ‖t‖ ≤ s/(2√w₀) (‖t‖² + w₀ matSq A)` for a
linear map `A` of `ℝ³` and vectors `x`, `t` with `‖x‖ ≤ s`. Here `w₀ > 0` and `s ≥ 0`, and the
hypothesis says `‖A‖² ≤ matSq A` for every `A`. -/
theorem pointwise_le {w₀ s : ℝ} (hw : 0 < w₀) (hs : 0 ≤ s) (h0 : OperatorSquareBoundHolds)
    (A : Space →L[ℝ] Space) (x t : Space) (hx : ‖x‖ ≤ s) :
    ‖A x‖ * ‖t‖ ≤ s / (2 * Real.sqrt w₀) * (‖t‖ ^ 2 + w₀ * matSq A) := by
  have hA : ‖A‖ ≤ Real.sqrt (matSq A) := Real.le_sqrt_of_sq_le (h0 A)
  have hF : Real.sqrt (matSq A) ^ 2 = matSq A := Real.sq_sqrt (matSq_nonneg A)
  have h1 : ‖A x‖ ≤ Real.sqrt (matSq A) * s :=
    (A.le_opNorm x).trans (mul_le_mul hA hx (norm_nonneg _) (Real.sqrt_nonneg _))
  have h2 : Real.sqrt (matSq A) * ‖t‖ ≤ (‖t‖ ^ 2 + w₀ * matSq A) / (2 * Real.sqrt w₀) := by
    have := mul_le_sq_add_mul_sq_div (a := Real.sqrt (matSq A)) (b := ‖t‖) hw
    rwa [hF] at this
  calc ‖A x‖ * ‖t‖ ≤ Real.sqrt (matSq A) * s * ‖t‖ :=
        mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
    _ = s * (Real.sqrt (matSq A) * ‖t‖) := by ring
    _ ≤ s * ((‖t‖ ^ 2 + w₀ * matSq A) / (2 * Real.sqrt w₀)) := mul_le_mul_of_nonneg_left h2 hs
    _ = s / (2 * Real.sqrt w₀) * (‖t‖ ^ 2 + w₀ * matSq A) := by ring

end ShiftSupInternal

open ShiftSupInternal in
/-- `MatrixFactsHolds` implies `ShiftSupTermHolds`. That is: for a profile field `(w, G, H)`,
`w₀ > 0`, `s ≥ 0` and a field `δ` with `|δ| ≤ s` everywhere,
`∫ |G δ| |tr H| ≤ s/(2√w₀) · stationaryEnergy w₀ G H`. -/
theorem shiftSupTerm_of (h0 : MatrixFactsHolds) : ShiftSupTermHolds := by
  intro Γ w₀ s w δ G H hw hs hP hδ
  have hGm : AEStronglyMeasurable G volume := hP.weak_gradient.2.1.aestronglyMeasurable
  have hHm : AEStronglyMeasurable (fun y => secondDerivTrace (H y)) volume := by
    simp_rw [trace_eq]
    refine Finset.aestronglyMeasurable_fun_sum
      (f := fun j y => ((H y).flip (unitVector j)) (unitVector j)) Finset.univ (fun j _ => ?_)
    have hj : AEStronglyMeasurable (fun y => (H y).flip (unitVector j)) volume :=
      (hP.weak_secondDeriv j).2.1.aestronglyMeasurable
    have h2 :=
      (ContinuousLinearMap.apply ℝ Space (unitVector j)).continuous.comp_aestronglyMeasurable hj
    exact h2
  have hT : Integrable (fun y => ‖secondDerivTrace (H y)‖ ^ 2) volume := by
    refine ⟨(hHm.norm.pow 2), ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun y => sq_nonneg _)]
    exact hP.sumSecondPartials_finite
  have hF : Integrable (fun y => matSq (G y)) volume := by
    refine ⟨continuous_matNorm.comp_aestronglyMeasurable hGm, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun y => matSq_nonneg _)]
    exact hP.gradient_finite
  have hsum : Integrable (fun y => s / (2 * Real.sqrt w₀) *
      (‖secondDerivTrace (H y)‖ ^ 2 + w₀ * matSq (G y))) volume :=
    (hT.add (hF.const_mul w₀)).const_mul _
  have hnn : 0 ≤ᵐ[volume] (fun y => s / (2 * Real.sqrt w₀) *
      (‖secondDerivTrace (H y)‖ ^ 2 + w₀ * matSq (G y))) :=
    ae_of_all _ fun y => mul_nonneg (by positivity)
      (add_nonneg (sq_nonneg _) (mul_nonneg hw.le (matSq_nonneg _)))
  calc (∫⁻ y, ENNReal.ofReal (‖G y (δ y)‖ * ‖secondDerivTrace (H y)‖))
      ≤ ∫⁻ y, ENNReal.ofReal (s / (2 * Real.sqrt w₀) *
          (‖secondDerivTrace (H y)‖ ^ 2 + w₀ * matSq (G y))) :=
        lintegral_mono fun y => ENNReal.ofReal_le_ofReal
          (pointwise_le hw hs h0.1 (G y) (δ y) (secondDerivTrace (H y)) (hδ y))
    _ = ENNReal.ofReal (∫ y, s / (2 * Real.sqrt w₀) *
          (‖secondDerivTrace (H y)‖ ^ 2 + w₀ * matSq (G y))) :=
        (ofReal_integral_eq_lintegral_ofReal hsum hnn).symm
    _ = ENNReal.ofReal (s / (2 * Real.sqrt w₀) * stationaryEnergy (fun _ => w₀) G H) := by
        rw [integral_const_mul, integral_add hT (hF.const_mul w₀)]
        rfl

end CertReduction

end Breakdown
