/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import CAS.ExactTactic

/-!
# Square-integrable logarithms across panel knots

A logarithmic knot contribution has finite square integral even when its
pointwise supremum is infinite. The primitive is continuous at zero, and its
nonnegative derivative proves integrability before the fundamental theorem
evaluates the integral.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace DeGregorio.Certificates.Residual

/-- The primitive of the squared absolute logarithm, with its continuous value at zero. -/
def logSquarePrimitive (x : ℝ) : ℝ :=
  x * Real.log x ^ 2 - 2 * x * Real.log x + 2 * x

/-- The elementary primitive differentiates at every nonzero argument. -/
private theorem hasDerivAt_logSquarePrimitive {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt logSquarePrimitive (Real.log x ^ 2) x := by
  unfold logSquarePrimitive
  cas using hx

/-- Multiplication by the coordinate removes the squared logarithm's singularity. -/
private theorem tendsto_mul_log_sq_nhdsGT_zero :
    Tendsto (fun x : ℝ ↦ x * Real.log x ^ 2) (𝓝[>] 0) (𝓝 0) := by
  have h := tendsto_log_mul_rpow_nhdsGT_zero (by norm_num : (0 : ℝ) < 1 / 2)
  simp only [← Real.sqrt_eq_rpow] at h
  have hs := h.pow 2
  norm_num only [zero_pow] at hs
  apply hs.congr'
  filter_upwards [self_mem_nhdsWithin] with x hx
  rw [mul_pow, Real.sq_sqrt (show 0 ≤ x from hx.le), mul_comm]

/-- The primitive extends continuously to the right endpoint of the logarithmic singularity. -/
theorem continuousOn_logSquarePrimitive_nonneg :
    ContinuousOn logSquarePrimitive (Ici 0) := by
  intro x hx
  by_cases hx0 : x = 0
  · subst x
    apply continuousWithinAt_Ioi_iff_Ici.mp
    change Tendsto logSquarePrimitive (𝓝[>] 0) (𝓝 (logSquarePrimitive 0))
    have hlog := tendsto_log_mul_rpow_nhdsGT_zero (by norm_num : (0 : ℝ) < 1)
    simp only [Real.rpow_one] at hlog
    have hid : Tendsto (fun x : ℝ ↦ x) (𝓝[>] 0) (𝓝 0) :=
      continuousAt_id.tendsto.mono_left nhdsWithin_le_nhds
    have h := (tendsto_mul_log_sq_nhdsGT_zero.sub (hlog.const_mul 2)).add
      (hid.const_mul 2)
    unfold logSquarePrimitive
    simpa only [logSquarePrimitive, mul_zero, sub_zero, zero_add, Real.log_zero,
      zero_mul, mul_comm (Real.log _), ← mul_assoc] using h
  · exact (hasDerivAt_logSquarePrimitive hx0).continuousAt.continuousWithinAt

/-- Squared logarithms are integrable on any finite interval, including across zero. -/
theorem intervalIntegrable_log_sq (a b : ℝ) :
    IntervalIntegrable (fun x : ℝ ↦ Real.log x ^ 2) volume a b := by
  apply intervalIntegrable_of_even (fun x ↦ by rw [Real.log_neg_eq_log])
  intro c hc
  apply (intervalIntegrable_iff_integrableOn_Ioc_of_le hc.le).mpr
  exact intervalIntegral.integrableOn_deriv_of_nonneg
    (continuousOn_logSquarePrimitive_nonneg.mono Icc_subset_Ici_self)
    (fun x hx ↦ hasDerivAt_logSquarePrimitive hx.1.ne') (fun x _ ↦ sq_nonneg _)

/-- The exact integral from zero keeps the singular endpoint inside the certified domain. -/
theorem integral_log_sq_from_zero {b : ℝ} (hb : 0 ≤ b) :
    (∫ x in 0..b, Real.log x ^ 2) = logSquarePrimitive b := by
  simpa only [logSquarePrimitive, Real.log_zero, zero_mul, mul_zero, sub_zero, add_zero] using
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hb
      (continuousOn_logSquarePrimitive_nonneg.mono Icc_subset_Ici_self)
      (fun x hx ↦ hasDerivAt_logSquarePrimitive hx.1.ne') (intervalIntegrable_log_sq 0 b)

end DeGregorio.Certificates.Residual
