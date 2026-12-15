module

public import BoussinesqBlowup.Boundary.Stability.ModeIntegrals
public import BoussinesqBlowup.Boundary.Stability.ModeErrors

/-!
# The numerical stream in the finite-rank transport

## Motivation
Which stream is left after extracting the corrected Poisson error from the exact mode velocity?

## The idea
Expand both Duhamel streams with the same coefficients. The exact spatial stream is the
numerical stream plus the corrected error stream minus the jet counterterm. Apply strain-free
velocity to that identity before taking any absolute values.

## Main results
* `numerical_modeStream_split` (family): the exact stream at one history splits algebraically.
* `strainFreeVelocity_numerical_modeStream` (family): the approximation and its remainder enter
  once, and the numerical stream retains the opposite jet correction.

## Relations
Uses `modeErrorSumStream_eq`, `sum_streamDuhamel_eq`, and `strainFreeVelocity_sum_smul`.

## What stays open
Enclosing the corrected numerical velocity in the physical finite-rank forcing table.
-/

public noncomputable section

namespace Boussinesq.BoundaryBlowup.FiniteRankData.SeparatedSolution

open MeasureTheory Set PDE PDE.Common

variable {D : FiniteRankData} (R : D.SeparatedSolution) {a : D.Mode → ℝ → ℝ} {t : ℝ}

/-- Regularity of a Duhamel stream follows from its spatial factors; no derivative of a time
coefficient is needed. -/
theorem contDiff_sum_streamDuhamel_of_repr (spatial : ∀ m, Fin (R.size m) → ℝ^2 → ℝ)
    (timeStream : D.Mode → ℝ → ℝ^2 → ℝ)
    (repr : ∀ m τ, timeStream m τ = ∑ k, R.coeff m k τ • spatial m k)
    {order : WithTop ℕ∞} (regular : ∀ m k, ContDiff ℝ order (spatial m k))
    (ht : 0 ≤ t) (hc : ∀ m, ContinuousOn (a m) (Icc 0 t)) :
    ContDiff ℝ order (∑ m, streamDuhamel (a m) (timeStream m) t) := by
  rw [R.sum_streamDuhamel_of_repr _ _ repr ht hc]
  simpa only [← Finset.sum_apply] using ContDiff.sum (s := Finset.univ) (fun m _ ↦
    contDiff_sum_smul _ (fun k ↦ R.remainderCoeff a m k t) _ fun k _ ↦ regular m k)

/-- At one history, subtract the assembled jet times the corrector from the numerical stream,
then add the corrected error stream. This recovers the exact Duhamel stream even at the wall. -/
theorem numerical_modeStream_split (h3 : ∀ m k j, ContDiff ℝ 3 ((R.field m k).component j))
    (h4 : ∀ m k, ContDiff ℝ 4 (R.numericalStream m k)) (ht : 0 ≤ t)
    (hc : ∀ m, ContinuousOn (a m) (Icc 0 t)) :
    ∑ m, streamDuhamel (a m) (D.solutionStream m) t = D.modeErrorSumStream a t +
      ((∑ m, streamDuhamel (a m) (D.numericalStream m) t) -
        (∑ m, ∑ k, R.remainderCoeff a m k t * mixedDerivAtOrigin (R.fieldError m k)) •
          modeErrorCorrector) := by
  rw [R.sum_streamDuhamel_eq ht hc, R.modeErrorSumStream_eq h3 h4 ht hc,
    R.sum_streamDuhamel_of_repr _ _ R.numericalStream_eq ht hc]
  funext y
  simp only [Pi.add_apply, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    Finset.sum_mul, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  unfold fieldErrorStream
  ring

/-- Strain-free velocity of the exact modes consists of the error remainder, its approximation
and the velocity of the jet-adjusted numerical stream. No table price or normalization at
infinity is needed for this identity between specified streams. -/
theorem strainFreeVelocity_numerical_modeStream (A : VelocityApproximation)
    (h3 : ∀ m k j, ContDiff ℝ 3 ((R.field m k).component j))
    (h4 : ∀ m k, ContDiff ℝ 4 (R.numericalStream m k)) (ht : 0 ≤ t)
    (hc : ∀ m, ContinuousOn (a m) (Icc 0 t)) (f : VelocityComponent) (x : ℝ^2) :
    let corrected := (∑ m, streamDuhamel (a m) (D.numericalStream m) t) -
      (∑ m, ∑ k, R.remainderCoeff a m k t * mixedDerivAtOrigin (R.fieldError m k)) •
        modeErrorCorrector
    strainFreeVelocity (∑ m, streamDuhamel (a m) (D.solutionStream m) t) f x =
      A.remainder (D.modeErrorSum a t) (D.modeErrorSumStream a t) f x +
        A.approx (D.modeErrorSum a t) f x + strainFreeVelocity corrected f x := by
  intro corrected
  have regular : ContDiff ℝ 2 corrected := by
    dsimp only [corrected]
    apply ContDiff.sub
    · exact (R.contDiff_sum_streamDuhamel_of_repr _ _ R.numericalStream_eq h4 ht hc).of_le
        (by norm_num)
    have smooth : ContDiff ℝ 2 modeErrorCorrector := contDiff_modeErrorCorrector.of_le (by simp)
    exact contDiff_const.smul smooth
  have errorRegular : ContDiff ℝ 2 (D.modeErrorSumStream a t) := by
    rw [R.modeErrorSumStream_eq h3 h4 ht hc]
    have spatial (m : D.Mode) (k : Fin (R.size m)) : ContDiff ℝ 2 (R.fieldErrorStream m k) :=
      ((R.contDiff_stream m k).sub ((h4 m k).of_le (by norm_num))).add
        (contDiff_const.mul (contDiff_modeErrorCorrector.of_le (by simp)))
    simpa only [← Finset.sum_apply] using ContDiff.sum (s := Finset.univ) (fun m _ ↦
      contDiff_sum_smul Finset.univ (fun k ↦ R.remainderCoeff a m k t) _ fun k _ ↦ spatial m k)
  have linear := strainFreeVelocity_sum_smul Finset.univ (fun _ : Fin 2 ↦ (1 : ℝ))
    ![D.modeErrorSumStream a t, corrected] (by
      intro index _; fin_cases index
      · exact errorRegular.contDiffOn
      · exact regular.contDiffOn) f x
  rw [R.numerical_modeStream_split h3 h4 ht hc]
  change strainFreeVelocity (D.modeErrorSumStream a t + corrected) f x = _
  rw [VelocityApproximation.remainder, sub_add_cancel]
  simpa [Fin.sum_univ_two] using linear

end Boussinesq.BoundaryBlowup.FiniteRankData.SeparatedSolution
