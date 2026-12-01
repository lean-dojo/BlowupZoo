/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Certificates.Residual.Quadrature.LogSquareIntegral
public import Mathlib.MeasureTheory.Function.L2Space
import CAS.CEGA
import Mathlib.Tactic.Inclusion.Extension.Core.Core
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses

/-!
# Integrated bounds for finite logarithmic sums

The same enclosing interval controls every translated knot logarithm. Weighted
Cauchy–Schwarz makes the bound depend on the total absolute coefficient mass,
so the estimate does not grow with the number of spline knots.
-/

@[expose] public noncomputable section

open Filter MeasureTheory Set

namespace DeGregorio.Certificates.Residual

/-- The enclosing logarithmic square integral is bounded across its singularity. -/
private theorem integral_log_sq_twenty_le :
    (∫ x in (-20 : ℝ)..20, Real.log x ^ 2) ≤ 200 := by
  have hn : (∫ x in (-20 : ℝ)..0, Real.log x ^ 2) =
      ∫ x in (0 : ℝ)..20, Real.log x ^ 2 := by
    simpa only [Real.log_neg_eq_log, neg_zero] using
      (intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := 20)
        (fun x : ℝ ↦ Real.log x ^ 2)).symm
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_log_sq (-20) 0) (intervalIntegrable_log_sq 0 20), hn,
    integral_log_sq_from_zero (by norm_num : (0 : ℝ) ≤ 20)]
  have hb (t : ℝ) (ht : t ∈ Icc (20 : ℝ) 20) :
      2 * (t * Real.log t ^ 2 - 2 * t * Real.log t + 2 * t) ≤ 200 := by cega
  simpa only [logSquarePrimitive, two_mul] using hb 20 ⟨le_rfl, le_rfl⟩

/-- A translated logarithm belongs to L² on any finite ordered interval. -/
theorem memLp_log_sub {a b : ℝ} (hab : a ≤ b) (y : ℝ) :
    MemLp (fun x : ℝ ↦ Real.log (x - y)) 2 (volume.restrict (Ioc a b)) := by
  apply (memLp_two_iff_integrable_sq (f := fun x : ℝ ↦ Real.log (x - y))
    (Real.measurable_log.comp (measurable_id.sub measurable_const)).aestronglyMeasurable).mpr
  apply (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp
  simpa only [sub_add_cancel] using
    (intervalIntegrable_log_sq (a - y) (b - y)).comp_sub_right y

/-- Every knot translate on the support uses the same absolute square budget. -/
theorem integral_log_sub_sq_le {y : ℝ} (hy : y ∈ Icc (-10 : ℝ) 10) :
    (∫ x in (0 : ℝ)..10, Real.log (x - y) ^ 2) ≤ 200 := by
  rw [intervalIntegral.integral_comp_sub_right (fun t : ℝ ↦ Real.log t ^ 2) y]
  exact (intervalIntegral.integral_mono_interval
    (by linarith [hy.2]) (by norm_num) (by linarith [hy.1])
    (Eventually.of_forall fun _ ↦ sq_nonneg _)
    (intervalIntegrable_log_sq (-20) 20)).trans integral_log_sq_twenty_le

/-- Finite L² sums cost the square of their absolute coefficient mass. -/
theorem integral_sum_mul_sq_le {α ι : Type*} [MeasurableSpace α] [Fintype ι]
    {μ : Measure α} (c : ι → ℝ) (f : ι → α → ℝ) {L : ℝ}
    (hf : ∀ i, MemLp (f i) 2 μ) (hL : ∀ i, (∫ x, f i x ^ 2 ∂μ) ≤ L) :
    (∫ x, (∑ i, c i * f i x) ^ 2 ∂μ) ≤ L * (∑ i, |c i|) ^ 2 := by
  have hsum := memLp_finsetSum Finset.univ (fun i _ ↦ (hf i).const_mul (c i))
  have hmajor : Integrable (fun x ↦
      (∑ i, |c i|) * ∑ i, |c i| * f i x ^ 2) μ :=
    (integrable_finsetSum _ (fun i _ ↦ (hf i).integrable_sq.const_mul |c i|)).const_mul _
  have hpoint (x : α) : (∑ i, c i * f i x) ^ 2 ≤
      (∑ i, |c i|) * ∑ i, |c i| * f i x ^ 2 := by
    apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
      (fun i _ ↦ abs_nonneg (c i))
      (fun i _ ↦ mul_nonneg (abs_nonneg (c i)) (sq_nonneg (f i x)))
    intro i _
    rw [mul_pow, ← mul_assoc, ← sq, sq_abs]
  calc
    _ ≤ ∫ x, (∑ i, |c i|) * ∑ i, |c i| * f i x ^ 2 ∂μ :=
      integral_mono_ae hsum.integrable_sq hmajor (Eventually.of_forall hpoint)
    _ = (∑ i, |c i|) * ∑ i, |c i| * ∫ x, f i x ^ 2 ∂μ := by
      rw [integral_const_mul, integral_finsetSum]
      · simp only [integral_const_mul]
      · exact fun i _ ↦ (hf i).integrable_sq.const_mul |c i|
    _ ≤ (∑ i, |c i|) * ∑ i, |c i| * L :=
      mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hL i) (abs_nonneg _))
        (Finset.sum_nonneg fun i _ ↦ abs_nonneg _)
    _ = _ := by rw [← Finset.sum_mul, ← mul_assoc, ← sq, mul_comm]

end DeGregorio.Certificates.Residual
