/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Stability.TimeDerivative.Coercivity.MixedMoment.Moments.Curvature

/-! # Midpoint error bounds for the regularized moment kernels

The explicit second derivatives control the quadrature remainder on any closed
panel below the singular endpoint. The first panel may include zero: clearing
the origin pole has made both kernels smooth there.
-/

@[expose] public section

noncomputable section

namespace DeGregorio.Stability.TimeDerivative.Coercivity.MixedMoment.Moments

open Set Filter Majorant CAS.Continuum
open scoped Topology

/-- The regularized origin kernel is twice differentiable across zero. -/
theorem contDiffAt_originKernel {x : ℝ} (hx : x ∈ Ioo (-10) 10) :
    ContDiffAt ℝ 2 originKernel x := by
  have hr := (sub_pos.mpr hx.2).ne'
  have hy : 10 + x ≠ 0 := by linarith only [hx.1]
  have hn := (kernelPolynomial_pos x).ne'
  have hlog := div_ne_zero hy hr
  unfold originKernel traceLog
  unfold kernelPolynomial at *
  fun_prop (disch := assumption)

/-- The regularized reflected kernel is twice differentiable across zero. -/
theorem contDiffAt_endpointKernel {x : ℝ} (hx : x ∈ Ioo (-10) 10) :
    ContDiffAt ℝ 2 endpointKernel x := by
  have hr := (sub_pos.mpr hx.2).ne'
  have hy : 10 + x ≠ 0 := by linarith only [hx.1]
  have hn := (kernelPolynomial_pos x).ne'
  have hden := mul_ne_zero hy hn
  have hlog := div_ne_zero hy hr
  unfold endpointKernel traceLog
  unfold kernelPolynomial at *
  fun_prop (disch := assumption)

/-- The explicit origin curvature equals the ordinary second derivative. -/
private theorem iteratedDeriv_originKernel {x : ℝ} (hx : x ∈ Ioo (-10) 10) :
    iteratedDeriv 2 originKernel x = originKernelSecond x := by
  have he : deriv originKernel =ᶠ[𝓝 x] originKernelDeriv := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
    exact (hasDerivAt_originKernel hy).deriv
  rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one,
    he.deriv_eq]
  exact (hasDerivAt_originKernelDeriv hx).deriv

/-- The explicit reflected curvature equals the ordinary second derivative. -/
private theorem iteratedDeriv_endpointKernel {x : ℝ} (hx : x ∈ Ioo (-10) 10) :
    iteratedDeriv 2 endpointKernel x = endpointKernelSecond x := by
  have he : deriv endpointKernel =ᶠ[𝓝 x] endpointKernelDeriv := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
    exact (hasDerivAt_endpointKernel hy).deriv
  rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one,
    he.deriv_eq]
  exact (hasDerivAt_endpointKernelDeriv hx).deriv

/-- A curvature enclosure gives a rigorous midpoint upper bound for the origin kernel. -/
theorem integral_originKernel_le_midpoint {a b C : ℝ} (hab : a < b)
    (ha : -10 < a) (hb : b < 10)
    (hC : ∀ x ∈ Icc a b, |originKernelSecond x| ≤ C) :
    (∫ x in a..b, originKernel x) ≤
      (b - a) * originKernel ((a + b) / 2) + C * (b - a) ^ 3 / 24 := by
  have hsub : Icc a b ⊆ Ioo (-10) 10 :=
    fun _ hx ↦ ⟨ha.trans_le hx.1, hx.2.trans_lt hb⟩
  exact integral_le_midpoint_of_second_deriv_bound hab
    (fun x hx ↦ contDiffAt_originKernel (hsub hx))
    (fun x hx ↦ by simpa only [iteratedDeriv_originKernel (hsub hx)] using hC x hx)

/-- A curvature enclosure gives a rigorous midpoint upper bound for the endpoint kernel. -/
theorem integral_endpointKernel_le_midpoint {a b C : ℝ} (hab : a < b)
    (ha : -10 < a) (hb : b < 10)
    (hC : ∀ x ∈ Icc a b, |endpointKernelSecond x| ≤ C) :
    (∫ x in a..b, endpointKernel x) ≤
      (b - a) * endpointKernel ((a + b) / 2) + C * (b - a) ^ 3 / 24 := by
  have hsub : Icc a b ⊆ Ioo (-10) 10 :=
    fun _ hx ↦ ⟨ha.trans_le hx.1, hx.2.trans_lt hb⟩
  exact integral_le_midpoint_of_second_deriv_bound hab
    (fun x hx ↦ contDiffAt_endpointKernel (hsub hx))
    (fun x hx ↦ by simpa only [iteratedDeriv_endpointKernel (hsub hx)] using hC x hx)

end DeGregorio.Stability.TimeDerivative.Coercivity.MixedMoment.Moments
