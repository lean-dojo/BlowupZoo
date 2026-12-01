/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Stability.TimeDerivative.Coercivity.MixedMoment.Moments.Normalization
public import CAS.Continuum.Quadrature.SecondOrder

/-! # Explicit curvature of the regularized moment kernels

The logarithmic trace factor is separated from its rational prefactor. This
keeps the curvature expression small enough for interval evaluation and retains
the cancellations at both endpoints before bounding the midpoint remainder.
-/

@[expose] public section

noncomputable section

namespace DeGregorio.Stability.TimeDerivative.Coercivity.MixedMoment.Moments

open Set Majorant

/-- The rational prefactor of the origin kernel. -/
def originPrefactor (x : ℝ) : ℝ :=
  10 * x ^ 2 * (10 - x) ^ 2 * (10 + x) / kernelPolynomial x

/-- First derivative of the origin rational prefactor. -/
def originPrefactorDeriv (x : ℝ) : ℝ :=
  10 * x * (x - 10) *
    (3 * x ^ 6 + 30 * x ^ 5 - 900 * x ^ 4 - 5000 * x ^ 3 +
      500000 * x ^ 2 + 1000000 * x - 20000000) / kernelPolynomial x ^ 2

/-- Second derivative of the origin rational prefactor. -/
def originPrefactorSecond (x : ℝ) : ℝ :=
  4000 * (3 * x ^ 9 - 90 * x ^ 8 - 7500 * x ^ 7 + 145000 * x ^ 6 -
    450000 * x ^ 5 - 10500000 * x ^ 4 + 475000000 * x ^ 3 -
    2250000000 * x ^ 2 - 15000000000 * x + 50000000000) / kernelPolynomial x ^ 3

/-- The rational prefactor of the reflected kernel. -/
def endpointPrefactor (x : ℝ) : ℝ :=
  10 * x ^ 4 / ((10 + x) * kernelPolynomial x)

/-- First derivative of the reflected rational prefactor. -/
def endpointPrefactorDeriv (x : ℝ) : ℝ :=
  -10 * x ^ 3 * (3 * x ^ 5 + 500 * x ^ 3 + 10000 * x ^ 2 - 300000 * x - 4000000) /
    ((10 + x) ^ 2 * kernelPolynomial x ^ 2)

/-- Second derivative of the reflected rational prefactor. -/
def endpointPrefactorSecond (x : ℝ) : ℝ :=
  20 * x ^ 2 * (9 * x ^ 10 + 4500 * x ^ 8 + 120000 * x ^ 7 -
    3150000 * x ^ 6 - 72000000 * x ^ 5 - 225000000 * x ^ 4 +
    15000000000 * x ^ 2 + 800000000000 * x + 6000000000000) /
      ((10 + x) ^ 3 * kernelPolynomial x ^ 3)

/-- The origin logarithmic factor after clearing its pole. -/
def originTrace (x : ℝ) : ℝ := x * traceLog x - 20

/-- First derivative of the regularized origin trace. -/
def originTraceDeriv (x : ℝ) : ℝ := traceLog x + 20 * x / ((10 - x) * (10 + x))

/-- Second derivative of the regularized origin trace. -/
def originTraceSecond (x : ℝ) : ℝ := 4000 / ((10 - x) ^ 2 * (10 + x) ^ 2)

/-- The reflected logarithmic factor after clearing its pole. -/
def endpointTrace (x : ℝ) : ℝ := (10 - x) * (10 + x) * traceLog x + 20 * x

/-- First derivative of the regularized reflected trace. -/
def endpointTraceDeriv (x : ℝ) : ℝ := 40 - 2 * x * traceLog x

/-- Second derivative of the regularized reflected trace. -/
def endpointTraceSecond (x : ℝ) : ℝ := -2 * traceLog x - 40 * x / ((10 - x) * (10 + x))

/-- The stated rational prefactor derivative is exact. -/
private theorem hasDerivAt_originPrefactor {x : ℝ} (hx : x ∈ Ioo (-10) 10) :
    HasDerivAt originPrefactor (originPrefactorDeriv x) x := by
  have hn := (kernelPolynomial_pos x).ne'
  have hy : 10 + x ≠ 0 := by linarith only [hx.1]
  have hnum := (((((hasDerivAt_id x).pow 2).const_mul 10).mul (((hasDerivAt_id x).const_sub
    10).pow 2)).mul ((hasDerivAt_id x).const_add 10))
  have hden := (((((hasDerivAt_id x).pow 4).const_mul 3).sub (((hasDerivAt_id x).pow
    2).const_mul 500)).add_const 100000)
  unfold originPrefactor originPrefactorDeriv
  convert hnum.div hden (show _ ≠ 0 from hn) using 1
  · funext y
    simp [kernelPolynomial]
  · norm_num [kernelPolynomial]
    field_simp [show 3 * x ^ 4 - 500 * x ^ 2 + 100000 ≠ 0 from hn, hy]
    ring

/-- The stated rational prefactor derivative is exact. -/
private theorem hasDerivAt_originPrefactorDeriv {x : ℝ} (hx : x ∈ Ioo (-10) 10) :
    HasDerivAt originPrefactorDeriv (originPrefactorSecond x) x := by
  have hn := (kernelPolynomial_pos x).ne'
  have hy : 10 + x ≠ 0 := by linarith only [hx.1]
  have hnum := ((((hasDerivAt_id x).const_mul 10).mul ((hasDerivAt_id x).sub_const 10)).mul
    (((((((((hasDerivAt_id x).pow 6).const_mul 3).add (((hasDerivAt_id x).pow 5).const_mul
    30)).sub (((hasDerivAt_id x).pow 4).const_mul 900)).sub (((hasDerivAt_id x).pow 3).const_mul
    5000)).add (((hasDerivAt_id x).pow 2).const_mul 500000)).add (((hasDerivAt_id x).pow
    1).const_mul 1000000)).sub (hasDerivAt_const x (20000000 : ℝ))))
  have hden := ((((((hasDerivAt_id x).pow 4).const_mul 3).sub (((hasDerivAt_id x).pow
    2).const_mul 500)).add_const 100000).pow 2)
  unfold originPrefactorDeriv originPrefactorSecond
  convert hnum.div hden (show _ ≠ 0 from pow_ne_zero 2 hn) using 1
  · funext y
    simp [kernelPolynomial]
  · norm_num [kernelPolynomial]
    field_simp [show 3 * x ^ 4 - 500 * x ^ 2 + 100000 ≠ 0 from hn, hy]
    ring

/-- The stated rational prefactor derivative is exact. -/
private theorem hasDerivAt_endpointPrefactor {x : ℝ} (hx : x ∈ Ioo (-10) 10) :
    HasDerivAt endpointPrefactor (endpointPrefactorDeriv x) x := by
  have hn := (kernelPolynomial_pos x).ne'
  have hy : 10 + x ≠ 0 := by linarith only [hx.1]
  have hnum := (((hasDerivAt_id x).pow 4).const_mul 10)
  have hden := (((hasDerivAt_id x).const_add 10).mul (((((hasDerivAt_id x).pow 4).const_mul
    3).sub (((hasDerivAt_id x).pow 2).const_mul 500)).add_const 100000))
  unfold endpointPrefactor endpointPrefactorDeriv
  convert hnum.div hden (show _ ≠ 0 from mul_ne_zero hy hn) using 1
  · funext y
    simp [kernelPolynomial]
  · norm_num [kernelPolynomial]
    field_simp [show 3 * x ^ 4 - 500 * x ^ 2 + 100000 ≠ 0 from hn, hy]
    ring

/-- The stated rational prefactor derivative is exact. -/
private theorem hasDerivAt_endpointPrefactorDeriv {x : ℝ} (hx : x ∈ Ioo (-10) 10) :
    HasDerivAt endpointPrefactorDeriv (endpointPrefactorSecond x) x := by
  have hn := (kernelPolynomial_pos x).ne'
  have hy : 10 + x ≠ 0 := by linarith only [hx.1]
  have hnum := ((((hasDerivAt_id x).pow 3).const_mul (-10)).mul (((((((hasDerivAt_id x).pow
    5).const_mul 3).add (((hasDerivAt_id x).pow 3).const_mul 500)).add (((hasDerivAt_id x).pow
    2).const_mul 10000)).sub (((hasDerivAt_id x).pow 1).const_mul 300000)).sub (hasDerivAt_const
    x (4000000 : ℝ))))
  have hden := ((((hasDerivAt_id x).const_add 10).pow 2).mul ((((((hasDerivAt_id x).pow
    4).const_mul 3).sub (((hasDerivAt_id x).pow 2).const_mul 500)).add_const 100000).pow 2))
  unfold endpointPrefactorDeriv endpointPrefactorSecond
  convert hnum.div hden (show _ ≠ 0 from mul_ne_zero (pow_ne_zero 2 hy) (pow_ne_zero 2 hn))
 using 1
  · funext y
    simp [kernelPolynomial]
  · norm_num [kernelPolynomial]
    field_simp [show 3 * x ^ 4 - 500 * x ^ 2 + 100000 ≠ 0 from hn, hy]
    ring

/-- The logarithm of the endpoint ratio has a rational derivative. -/
private theorem hasDerivAt_traceLog {x : ℝ} (hx : x ∈ Ioo (-10) 10) :
    HasDerivAt traceLog (20 / ((10 - x) * (10 + x))) x := by
  have hr := (sub_pos.mpr hx.2).ne'
  have hy : 10 + x ≠ 0 := by linarith only [hx.1]
  have h := (((hasDerivAt_id x).const_add 10).div
    ((hasDerivAt_id x).const_sub 10) hr).log (div_ne_zero hy hr)
  unfold traceLog
  convert h using 1
  · rfl
  · norm_num
    field_simp
    ring

/-- The stated logarithmic trace derivative is exact. -/
private theorem hasDerivAt_originTrace {x : ℝ} (hx : x ∈ Ioo (-10) 10) :
    HasDerivAt originTrace (originTraceDeriv x) x := by
  unfold originTrace originTraceDeriv
  convert ((hasDerivAt_id x).mul (hasDerivAt_traceLog hx)).sub_const 20 using 1
  · rfl
  · norm_num
    ring

/-- The stated logarithmic trace derivative is exact. -/
private theorem hasDerivAt_originTraceDeriv {x : ℝ} (hx : x ∈ Ioo (-10) 10) :
    HasDerivAt originTraceDeriv (originTraceSecond x) x := by
  have hr := (sub_pos.mpr hx.2).ne'
  have hy : 10 + x ≠ 0 := by linarith only [hx.1]
  have hd := ((hasDerivAt_id x).const_sub 10).mul ((hasDerivAt_id x).const_add 10)
  have h := (hasDerivAt_traceLog hx).add
    (((hasDerivAt_id x).const_mul 20).div hd (mul_ne_zero hr hy))
  convert h using 1
  · rfl
  · dsimp [originTraceSecond]
    field_simp
    ring

/-- The stated logarithmic trace derivative is exact. -/
private theorem hasDerivAt_endpointTrace {x : ℝ} (hx : x ∈ Ioo (-10) 10) :
    HasDerivAt endpointTrace (endpointTraceDeriv x) x := by
  have hr := (sub_pos.mpr hx.2).ne'
  have hy : 10 + x ≠ 0 := by linarith only [hx.1]
  have h := ((((hasDerivAt_id x).const_sub 10).mul
    ((hasDerivAt_id x).const_add 10)).mul (hasDerivAt_traceLog hx)).add
      ((hasDerivAt_id x).const_mul 20)
  convert h using 1
  · rfl
  · dsimp [endpointTraceDeriv]
    field_simp
    ring

/-- The stated logarithmic trace derivative is exact. -/
private theorem hasDerivAt_endpointTraceDeriv {x : ℝ} (hx : x ∈ Ioo (-10) 10) :
    HasDerivAt endpointTraceDeriv (endpointTraceSecond x) x := by
  unfold endpointTraceDeriv endpointTraceSecond
  convert (((hasDerivAt_id x).const_mul 2).mul (hasDerivAt_traceLog hx)).const_sub 40
    using 1
  · rfl
  · norm_num
    ring

/-- The product rule for a prefactor times a squared trace: if `p` and `t` have derivatives `dp`
and `dt` at `x`, then `p * t ^ 2` has derivative `dp * t x ^ 2 + 2 * p x * t x * dt`. -/
private theorem hasDerivAt_mul_sq {p t : ℝ → ℝ} {x dp dt : ℝ}
    (hp : HasDerivAt p dp x) (ht : HasDerivAt t dt x) :
    HasDerivAt (fun y ↦ p y * t y ^ 2) (dp * t x ^ 2 + 2 * p x * t x * dt) x := by
  refine (hp.mul (ht.pow 2)).congr_deriv ?_
  dsimp
  ring

/-- The product rule for the first derivative of `p * t ^ 2`: if `p` and `t` have derivatives
`p' x` and `t' x` at `x`, and `p'` and `t'` have derivatives `dp'` and `dt'` there, then
`p' * t ^ 2 + 2 * p * t * t'` has derivative
`dp' * t x ^ 2 + 4 * p' x * t x * t' x + 2 * p x * (t' x ^ 2 + t x * dt')` at `x`. -/
private theorem hasDerivAt_mul_sq_deriv {p p' t t' : ℝ → ℝ} {x dp' dt' : ℝ}
    (hp' : HasDerivAt p' dp' x) (ht' : HasDerivAt t' dt' x)
    (hp : HasDerivAt p (p' x) x) (ht : HasDerivAt t (t' x) x) :
    HasDerivAt (fun y ↦ p' y * t y ^ 2 + 2 * p y * t y * t' y)
      (dp' * t x ^ 2 + 4 * p' x * t x * t' x + 2 * p x * (t' x ^ 2 + t x * dt')) x := by
  refine ((hp'.mul (ht.pow 2)).add (((hp.const_mul 2).mul ht).mul ht')).congr_deriv ?_
  dsimp
  ring

/-- First derivative of the origin kernel, in product form. -/
def originKernelDeriv (x : ℝ) : ℝ :=
  originPrefactorDeriv x * originTrace x ^ 2 +
    2 * originPrefactor x * originTrace x * originTraceDeriv x

/-- Second derivative of the origin kernel, retaining its logarithmic cancellations. -/
def originKernelSecond (x : ℝ) : ℝ :=
  originPrefactorSecond x * originTrace x ^ 2 +
    4 * originPrefactorDeriv x * originTrace x * originTraceDeriv x +
    2 * originPrefactor x *
      (originTraceDeriv x ^ 2 + originTrace x * originTraceSecond x)

/-- The product-form first derivative differentiates the regularized kernel. -/
theorem hasDerivAt_originKernel {x : ℝ} (hx : x ∈ Ioo (-10) 10) :
    HasDerivAt originKernel (originKernelDeriv x) x := by
  have he : originKernel = fun y ↦ originPrefactor y * originTrace y ^ 2 := by
    funext y
    unfold originKernel originPrefactor originTrace
    ring
  rw [he]
  exact hasDerivAt_mul_sq (hasDerivAt_originPrefactor hx) (hasDerivAt_originTrace hx)

/-- Differentiating once more gives the stated curvature. -/
theorem hasDerivAt_originKernelDeriv {x : ℝ} (hx : x ∈ Ioo (-10) 10) :
    HasDerivAt originKernelDeriv (originKernelSecond x) x :=
  hasDerivAt_mul_sq_deriv (hasDerivAt_originPrefactorDeriv hx) (hasDerivAt_originTraceDeriv hx)
    (hasDerivAt_originPrefactor hx) (hasDerivAt_originTrace hx)

/-- First derivative of the endpoint kernel, in product form. -/
def endpointKernelDeriv (x : ℝ) : ℝ :=
  endpointPrefactorDeriv x * endpointTrace x ^ 2 +
    2 * endpointPrefactor x * endpointTrace x * endpointTraceDeriv x

/-- Second derivative of the endpoint kernel, retaining its logarithmic cancellations. -/
def endpointKernelSecond (x : ℝ) : ℝ :=
  endpointPrefactorSecond x * endpointTrace x ^ 2 +
    4 * endpointPrefactorDeriv x * endpointTrace x * endpointTraceDeriv x +
    2 * endpointPrefactor x *
      (endpointTraceDeriv x ^ 2 + endpointTrace x * endpointTraceSecond x)

/-- The product-form first derivative differentiates the regularized kernel. -/
theorem hasDerivAt_endpointKernel {x : ℝ} (hx : x ∈ Ioo (-10) 10) :
    HasDerivAt endpointKernel (endpointKernelDeriv x) x := by
  have he : endpointKernel = fun y ↦ endpointPrefactor y * endpointTrace y ^ 2 := by
    funext y
    unfold endpointKernel endpointPrefactor endpointTrace
    ring
  rw [he]
  exact hasDerivAt_mul_sq (hasDerivAt_endpointPrefactor hx) (hasDerivAt_endpointTrace hx)

/-- Differentiating once more gives the stated curvature. -/
theorem hasDerivAt_endpointKernelDeriv {x : ℝ} (hx : x ∈ Ioo (-10) 10) :
    HasDerivAt endpointKernelDeriv (endpointKernelSecond x) x :=
  hasDerivAt_mul_sq_deriv (hasDerivAt_endpointPrefactorDeriv hx)
    (hasDerivAt_endpointTraceDeriv hx) (hasDerivAt_endpointPrefactor hx)
    (hasDerivAt_endpointTrace hx)

end DeGregorio.Stability.TimeDerivative.Coercivity.MixedMoment.Moments
