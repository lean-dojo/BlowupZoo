/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/EndpointPrimitiveAdjoint.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Euler.Torus.Endpoint.Density
public import Euler.Torus.Endpoint.Primitive
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# The time primitive is skew on paths of mean zero

For square integrable paths `u`, `v` on `(0, T]` with values in a real Hilbert space and their
primitives `J u`, `J v` from time zero, integration by parts gives
`⟪J u, v⟫ + ⟪u, J v⟫ = ⟪∫₀ᵀ u, ∫₀ᵀ v⟫`. `TorusEuler.endpointPrimitiveLp_inner_eq_neg_inner` is the
case `∫₀ᵀ v = 0`: then `⟪J u, v⟫ = -⟪u, J v⟫`, so the primitive is skew against paths of mean zero.
`Euler.Torus.Endpoint.MixedConcreteOperator` and `Euler.Torus.Paper.AppendixAInverse` use it to
compute `⟨(K - JΩ) v, v⟩` for the path operator `K - JΩ`.

## Motivation

In the proof of Theorem A.1 the paper notes that, for a path `w` of time mean zero in
`L²(I; ℝ³)`, the adjoint of the primitive is `J* w = -J w`, and it deduces
`⟨(K - JΩ) w, w⟩ = ∫ (K w · w + Ω w · J w) dt` at each label (Appendix A). Why does the term with
`JΩ` take this form? This module proves the integration by parts in time behind it, for paths
that are only square integrable. The identity turns the coercivity of the label form of
Lemma 4.1 into the coercivity of the operator `K - JΩ` on paths, which is the hypothesis (A.4)
of Lemma A.2.

## The idea

Let `u` and `v` be square integrable paths on `(0, T]` with values in a Hilbert space, and let
`J u`, `J v` be their primitives. These are absolutely continuous and have the derivatives `u`
and `v` at almost every time, so `t ↦ ⟨J u(t), J v(t)⟩` is absolutely continuous with derivative
`⟨u, J v⟩ + ⟨J u, v⟩`. Integrating over `(0, T)` gives
`⟨J u, v⟩ + ⟨u, J v⟩ = ⟨∫₀ᵀ u, ∫₀ᵀ v⟩`, because both primitives vanish at time zero. If `v` has
time integral zero, the right side vanishes and `⟨J u, v⟩ = -⟨u, J v⟩`.

## Main results

* **lemma** `TorusEuler.endpointPrimitiveLp_inner_add_inner_eq`: for `T ≥ 0` and all `u`, `v` in
  `L²((0, T]; E)`, `E` a real Hilbert space, `⟪J u, v⟫ + ⟪u, J v⟫ = ⟪∫₀ᵀ u, ∫₀ᵀ v⟫`, with the
  first two inner products in `L²` and the last in `E`.
* **lemma** `TorusEuler.endpointPrimitiveLp_inner_eq_neg_inner`: if moreover `∫₀ᵀ v = 0`, then
  `⟪J u, v⟫ = -⟪u, J v⟫`.

## Relations

The module uses the primitive `TorusEuler.endpointPrimitiveLp` with
`TorusEuler.absolutelyContinuousOnInterval_endpointPrimitive` and
`TorusEuler.ae_hasDerivAt_endpointPrimitive` (`Euler.Torus.Endpoint.Primitive`), and the time
integral `TorusEuler.endpointIntegral` (`Euler.Torus.Endpoint.Density`). The second lemma is a
corollary of the first. It is used by `TorusEuler.endpointMixedPathCoefficient_inner_eq_energy`
(`Euler.Torus.Endpoint.MixedConcreteOperator`), from which the coercivity
`TorusEuler.endpointMixedPathCoefficient_coercive` of `K - JΩ` follows, and by
`TorusEuler.endpointMixedPathCoefficient_inner_eq_sobolevEnergy`
(`Euler.Torus.Paper.AppendixAInverse`).

## What stays open

Nothing of the endpoint problem is proved here: the lemmas are about two paths in time. The
coercivity itself is proved in `Euler.Torus.Endpoint.L2Coercivity` and
`Euler.Torus.Endpoint.MixedConcreteOperator`.
-/

@[expose] public section

open MeasureTheory Set
open scoped InnerProductSpace

namespace TorusEuler

variable {E : Type*} [NormedAddCommGroup E]

private theorem absolutelyContinuousOnInterval_norm {f : ℝ → E} {a b : ℝ}
    (hf : AbsolutelyContinuousOnInterval f a b) :
    AbsolutelyContinuousOnInterval (fun t => ‖f t‖) a b := by
  rw [absolutelyContinuousOnInterval_iff] at hf ⊢
  intro ε hε
  obtain ⟨δ, hδ, hbound⟩ := hf ε hε
  refine ⟨δ, hδ, fun intervals hIntervals hlen => ?_⟩
  refine lt_of_le_of_lt (Finset.sum_le_sum fun i _ => dist_norm_norm_le _ _) ?_
  simpa only [dist_eq_norm] using hbound intervals hIntervals hlen

variable [InnerProductSpace ℝ E]

private theorem absolutelyContinuousOnInterval_inner {f g : ℝ → E} {a b : ℝ}
    (hf : AbsolutelyContinuousOnInterval f a b) (hg : AbsolutelyContinuousOnInterval g a b) :
    AbsolutelyContinuousOnInterval (fun t => ⟪f t, g t⟫_ℝ) a b := by
  have hf' := absolutelyContinuousOnInterval_norm hf
  have hg' := absolutelyContinuousOnInterval_norm hg
  have hsum := absolutelyContinuousOnInterval_norm (hf.add hg)
  have h := (((hsum.fun_mul hsum).fun_sub (hf'.fun_mul hf')).fun_sub
    (hg'.fun_mul hg')).const_mul (1 / 2 : ℝ)
  convert h using 1
  ext t
  simp only [Pi.add_apply, ← pow_two, norm_add_sq_real]
  ring

variable [CompleteSpace E]

local notation "timeMeasure" T => volume.restrict (Ioc (0 : ℝ) T)

/-- Integration by parts for the time primitives of two square-integrable paths.

Let `T ≥ 0` and let `u`, `v` be in `L²((0, T]; E)` for a real Hilbert space `E`. With `J` the
primitive from time zero, `⟪J u, v⟫ + ⟪u, J v⟫ = ⟪∫₀ᵀ u, ∫₀ᵀ v⟫`; the two inner products on the
left are those of `L²`. The skewness of `J` on paths of mean zero is its corollary. The proof
integrates the derivative of the absolutely continuous function `t ↦ ⟪J u(t), J v(t)⟫` over
`(0, T)`; both primitives vanish at time zero. -/
theorem endpointPrimitiveLp_inner_add_inner_eq (T : ℝ) (hT : 0 ≤ T)
    (u v : Lp E 2 (timeMeasure T)) :
    ⟪endpointPrimitiveLp hT u, v⟫_ℝ + ⟪u, endpointPrimitiveLp hT v⟫_ℝ =
      ⟪endpointIntegral T u, endpointIntegral T v⟫_ℝ := by
  let Ju := endpointPrimitiveLp hT u
  let Jv := endpointPrimitiveLp hT v
  have hu := intervalIntegrable_velocity_of_memLp hT (Lp.memLp u)
  have hv := intervalIntegrable_velocity_of_memLp hT (Lp.memLp v)
  have hAC := absolutelyContinuousOnInterval_inner
    (absolutelyContinuousOnInterval_endpointPrimitive hT hu)
    (absolutelyContinuousOnInterval_endpointPrimitive hT hv)
  rw [L2.inner_def, L2.inner_def, ← integral_add (L2.integrable_inner Ju v)
    (L2.integrable_inner u Jv)]
  rw [← intervalIntegral.integral_of_le hT]
  have hterminal (w : Lp E 2 (timeMeasure T)) :
      endpointPrimitive w T = endpointIntegral T w := by
    rw [endpointPrimitive, intervalIntegral.integral_of_le hT, endpointIntegral_apply]
  rw [← hterminal u, ← hterminal v]
  have h := hAC.integral_deriv_eq_sub
  rw [endpointPrimitive_zero, endpointPrimitive_zero, inner_zero_left, sub_zero] at h
  rw [← h]
  rw [intervalIntegral.integral_of_le hT, intervalIntegral.integral_of_le hT]
  apply integral_congr_ae
  filter_upwards [endpointPrimitiveLp_apply_ae hT u, endpointPrimitiveLp_apply_ae hT v,
    ae_hasDerivAt_endpointPrimitive hT hu, ae_hasDerivAt_endpointPrimitive hT hv]
    with t hJu hJv hdu hdv
  rw [hJu, hJv]
  exact (hdu.inner ℝ hdv).deriv.symm

/-- The time primitive is skew under pairing against a zero-time-mean test path.

Let `T ≥ 0` and let `u`, `v` be in `L²((0, T]; E)` with `∫₀ᵀ v = 0`. Then
`⟪J u, v⟫ = -⟪u, J v⟫`. This is the relation `J* w = -J w` of Appendix A of the paper for paths of
time mean zero. It gives `⟨(K - JΩ) w, w⟩ = ∫ (K w · w + Ω w · J w) dt`, so that the coercivity of
the label form becomes the coercivity of `K - JΩ` on paths
(`endpointMixedPathCoefficient_inner_eq_energy`). It is `endpointPrimitiveLp_inner_add_inner_eq`
with a right side that vanishes. -/
theorem endpointPrimitiveLp_inner_eq_neg_inner {T : ℝ} (hT : 0 ≤ T)
    (u v : Lp E 2 (timeMeasure T)) (hv : endpointIntegral T v = 0) :
    ⟪endpointPrimitiveLp hT u, v⟫_ℝ = -⟪u, endpointPrimitiveLp hT v⟫_ℝ := by
  have h := endpointPrimitiveLp_inner_add_inner_eq T hT u v
  rw [hv, inner_zero_right] at h
  exact eq_neg_of_add_eq_zero_left h

end TorusEuler
