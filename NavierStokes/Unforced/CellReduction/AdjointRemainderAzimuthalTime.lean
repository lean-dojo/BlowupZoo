/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import Mathlib
public import NavierStokes.Unforced.CellReduction.AdjointRemainderAzimuthalParts
public import PDE.Analysis.Fourier.Series

/-!
# Orthogonality in time of the phases of an azimuthal remainder

Phases `e^{2πi f σ}` with different integer frequencies are orthogonal on `[0, 1]`, which removes
the cross terms of an azimuthal remainder over a period.
`Breakdown.AdjointDefect.AzimuthalParts.timeModeSum` (`TimeModeSumHolds`): for measurable `a_p` and
frequencies `f_p` that are pairwise different on `S`, `∫₀¹ ∫ |y|² |Σ_{p ∈ S} e^{2πi f_p σ} a_p(y)|²
≤ Σ_{p ∈ S} ∫ |y|² |a_p|²`. `Breakdown.AdjointDefect.remainderAzimuthalHolds_proof` passes it to
`Breakdown.AdjointDefect.AzimuthalParts.remainderAzimuthalHolds_of`, which applies it to each group
of terms with one component and one order.

## Motivation

An azimuthal remainder depends on time through `Σ_p e^{2πi f_p σ} a_p(y)` with integer
frequencies. On a time slice the dual bound involves the second moment of such a sum. After
integration over the period it should involve only the sum of the second moments of the
`a_p`. This module proves that. It serves the cell chain, in the step from a cell system to an
extended certificate (question `unforced`).

## The idea

`∫₀¹ e^{2πi n σ} dσ` is `1` for `n = 0` and `0` for every other integer `n`. So for pairwise
different integer frequencies `f_p` and complex numbers `c_p`,
`∫₀¹ |Σ_p e^{2πi f_p σ} c_p|² dσ = Σ_p |c_p|²`. This is applied at each point `y` with
`c_p = a_p(y)` and the weight `|y|²`, and the order of the integrations in `σ` and `y` is
exchanged.

## Main results

* **general lemma** `Breakdown.AdjointDefect.AzimuthalParts.timeModeSum`: `TimeModeSumHolds`. For
  measurable `a_p : ℝ³ → ℂ` and integer frequencies that are pairwise different on a finite
  set `S`, `∫₀¹ ∫ |y|² |Σ_{p ∈ S} e^{2πi f_p σ} a_p(y)|² ≤ Σ_{p ∈ S} ∫ |y|² |a_p|²`.

and 2 further lemmas.

## Relations

`Breakdown.AdjointDefect.AzimuthalParts.TimeModeSumHolds` is defined in
`NavierStokes.Unforced.CellReduction.AdjointRemainderAzimuthalParts`.
`Breakdown.AdjointDefect.AzimuthalParts.remainderAzimuthalHolds_of` applies the result to each
group of terms with one component and one order; within a group the frequencies are pairwise
different by `Breakdown.AdjointDefect.AzimuthalParts.Internal.groupSet_injOn`.

The module uses the shared lemmas `PDE.Analysis.integral_exp_two_pi_int_mul_I` of
`PDE.Analysis.Complex.Exponential`.

The module uses the shared lemmas `PDE.Analysis.integral_sq_norm_sum_exp_mul` and
`PDE.Analysis.lintegral_ofReal_mul_sq_norm_sum_exp` of `PDE.Analysis.Fourier.Series`.

## What stays open

Nothing: the lemma is proved in full generality as stated.
-/

open PDE.Analysis

@[expose] public section

open scoped ENNReal
open MeasureTheory

noncomputable section

namespace Breakdown

namespace AdjointDefect

namespace AzimuthalParts

/-- For integer frequencies `f_p` that are pairwise different on a finite set `S`, `∫₀¹ ∫ |y|² |Σ_{p
∈ S} e^{2πi f_p σ} a_p(y)|² ≤ Σ_{p ∈ S} ∫ |y|² |a_p|²`. The amplitudes `a_p : ℝ³ → ℂ` are
measurable, and the outer integral is over the time `σ` in `[0, 1]`. This is the proposition
`TimeModeSumHolds`. -/
theorem timeModeSum : TimeModeSumHolds := by
  intro N a f S hf ha
  set b : Fin N → Space → ℂ := fun p => (ha p).mk (a p)
  have hb : ∀ p, Measurable (b p) := fun p => (ha p).stronglyMeasurable_mk.measurable
  have hab : ∀ᵐ y ∂(volume : Measure Space), ∀ p, a p y = b p y :=
    ae_all_iff.2 (fun p => (ha p).ae_eq_mk)
  have hleft : ∀ σ : ℝ, (∫⁻ y, ENNReal.ofReal (‖y‖ ^ 2 *
      ‖∑ p ∈ S, Complex.exp (2 * (Real.pi : ℂ) * (f p : ℂ) * (σ : ℂ) * Complex.I) * a p y‖ ^ 2)) =
      ∫⁻ y, ENNReal.ofReal (‖y‖ ^ 2 *
      ‖∑ p ∈ S, Complex.exp (2 * (Real.pi : ℂ) * (f p : ℂ) * (σ : ℂ) * Complex.I) * b p y‖ ^ 2) := by
    intro σ
    apply lintegral_congr_ae
    filter_upwards [hab] with y hy
    simp only [hy]
  have hright : ∀ p, (∫⁻ y, ENNReal.ofReal (‖y‖ ^ 2 * ‖a p y‖ ^ 2)) =
      ∫⁻ y, ENNReal.ofReal (‖y‖ ^ 2 * ‖b p y‖ ^ 2) := by
    intro p
    apply lintegral_congr_ae
    filter_upwards [hab] with y hy
    simp only [hy]
  simp_rw [hleft, hright]
  have hjoint : Measurable (Function.uncurry fun (σ : ℝ) (y : Space) => ENNReal.ofReal (‖y‖ ^ 2 *
      ‖∑ p ∈ S, Complex.exp (2 * (Real.pi : ℂ) * (f p : ℂ) * (σ : ℂ) * Complex.I) * b p y‖ ^ 2)) := by
    apply ENNReal.measurable_ofReal.comp
    apply Measurable.mul
    · exact (continuous_norm.comp continuous_snd).measurable.pow_const 2
    · apply Measurable.pow_const
      apply Measurable.norm
      apply Finset.measurable_sum
      intro p _
      apply Measurable.mul
      · exact (by fun_prop : Continuous fun z : ℝ × Space =>
          Complex.exp (2 * (Real.pi : ℂ) * (f p : ℂ) * (z.1 : ℂ) * Complex.I)).measurable
      · exact (hb p).comp measurable_snd
  rw [lintegral_lintegral_swap hjoint.aemeasurable]
  have hpt : ∀ y : Space, (∫⁻ σ in Set.Icc (0 : ℝ) 1, ENNReal.ofReal (‖y‖ ^ 2 *
      ‖∑ p ∈ S, Complex.exp (2 * (Real.pi : ℂ) * (f p : ℂ) * (σ : ℂ) * Complex.I) * b p y‖ ^ 2)) =
      ∑ p ∈ S, ENNReal.ofReal (‖y‖ ^ 2 * ‖b p y‖ ^ 2) := by
    intro y
    rw [lintegral_ofReal_mul_sq_norm_sum_exp f S hf (fun p => b p y) (‖y‖ ^ 2) (by positivity),
      Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg (fun p _ => by positivity)]
  simp_rw [hpt]
  rw [lintegral_finsetSum]
  intro p _
  apply ENNReal.measurable_ofReal.comp
  exact ((continuous_norm.measurable.pow_const 2).mul ((hb p).norm.pow_const 2))

end AzimuthalParts

end AdjointDefect

end Breakdown
