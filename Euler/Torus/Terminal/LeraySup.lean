/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/TerminalLeraySup.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Euler.Torus.Fourier.PeriodicLerayHolderLift

/-!
# A pointwise bound for the Leray projection by the suprema of a field and of its gradient

A differentiable function with `|f| ≤ A` and `|∇f| ≤ B` everywhere is Hölder continuous of exponent
`1/2` with norm at most `3A + B`, and the Leray projection `ℙ` is bounded on that Hölder space.
`TorusEuler.norm_periodicLerayHolderLift_le_sup_and_fderiv` concludes: a differentiable periodic
vector field `f` with these two bounds has `‖ℙf(x)‖ ≤ √2 ‖ℙ‖ (3A + B)` at every `x`. Here `‖ℙ‖` is
the norm of `endpointStrongSpatialLeray`, the projection on the half-Hölder space of the torus.
`Euler.Torus.Terminal.ParentTime` uses the bound for the time derivatives of a stage velocity.

## Motivation

By equation (7.5) of the paper, `∂ₜU_j = -ℙ div (U_j ⊗ U_j) + R_j`, the time derivative of order
`q` of a stage velocity is the Leray projection `ℙ` of a divergence of products of time
derivatives of lower order, plus a time derivative of the residual. Section 2 of the auxiliary
note bounds it in the supremum norm (the paragraph on the time derivatives of the parent). The
projection `ℙ` is not bounded on bounded functions, and the note uses that it is bounded on
`C^{0,1/2}`. Which pointwise bound for `ℙf` follows, in terms of quantities that the Bernstein
inequality controls for fields of bounded frequency? This module gives it. It is needed for the
bounds of Lemma 1.3 of the note, for the auxiliary theorem on terminal smoothness.

## The idea

A differentiable function with `|f| ≤ A` and `|∇f| ≤ B` everywhere is Hölder continuous of
exponent `1/2`: for an increment `v` with `|v| ≤ 1` the mean value inequality gives
`|f(x + v) - f(x)| ≤ B |v| ≤ B |v|^(1/2)`, and for `|v| > 1` the difference is at most
`2A ≤ 2A |v|^(1/2)`. So the `C^{0,1/2}` norm is at most `3A + B`. A periodic function of this
class defines a function on the torus, on which the Leray projection is a bounded operator of
the Hölder space, and the value of a Hölder function at a point is at most its norm.

## Main results

* **lemma** `TorusEuler.spatialHolderHalf_zero_of_uniform_value_and_fderiv`: a differentiable
  `f : ℝ³ → E` with `‖f x‖ ≤ A` and `‖∇f(x)‖ ≤ B` for all `x` is of class `C^{0,1/2}`, with norm
  at most `3A + B`.
* **lemma** `TorusEuler.norm_periodicLerayHolderLift_le_sup_and_fderiv`: for a differentiable
  periodic vector field `f` with these two bounds, `‖ℙf(x)‖ ≤ √2 ‖ℙ‖ (3A + B)` at every `x`,
  where `‖ℙ‖` is the norm of the Leray projection on the half-Hölder space of the torus.

## Relations

The Leray projection on periodic fields of `ℝ³` is `TorusEuler.periodicLerayHolderLift`
(`Euler.Torus.Fourier.PeriodicLerayHolderLift`), the lift of the operator
`TorusEuler.endpointStrongSpatialLeray` (`Euler.Torus.Endpoint.ConcreteProjection`). The passage
from a periodic Hölder function to the torus, with the factor `√2`, is
`TorusEuler.exists_halfHolder_of_spatialHolderHalf_zero`. The second lemma is used in
`Euler.Torus.Terminal.ParentTime` to bound the time derivatives of a stage velocity.

## What stays open

Nothing is assumed beyond differentiability, periodicity and the two bounds. The norm of the
Leray projection on the Hölder space is a fixed number that is not computed.
-/

@[expose] public section

open Set

namespace TorusEuler

/-- Uniform zeroth and first spatial jet bounds control the half-Hölder norm
on the Euclidean lift. If `f : ℝ³ → E` is differentiable with `‖f x‖ ≤ A` and `‖fderiv ℝ f x‖ ≤ B`
for all `x`, then `f` is of class `C^{0,1/2}` and its norm `spatialHolderHalfNorm 0 f`, the
supremum plus the Hölder seminorm, is at most `3 * A + B`. It reduces the Hölder norm that the
Leray projection needs to two suprema. The proof bounds the increment over `v` by `B ‖v‖` when
`‖v‖ ≤ 1` and by `2 * A` otherwise, so the Hölder quotient is at most `2 * A + B`. -/
theorem spatialHolderHalf_zero_of_uniform_value_and_fderiv {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : Vec3 → E} (hf : Differentiable ℝ f)
    {A B : ℝ} (hSup : ∀ x, ‖f x‖ ≤ A) (hFDeriv : ∀ x, ‖fderiv ℝ f x‖ ≤ B) :
    SpatialHolderHalf 0 f ∧ spatialHolderHalfNorm 0 f ≤ 3 * A + B := by
  have hA : 0 ≤ A := (norm_nonneg (f 0)).trans (hSup 0)
  have hB : 0 ≤ B := (norm_nonneg (fderiv ℝ f 0)).trans (hFDeriv 0)
  have hK : 0 ≤ 2 * A + B := by positivity
  have hIncrement (x v : Vec3) : ‖f (x + v) - f x‖ ≤ (2 * A + B) * Real.sqrt ‖v‖ := by
    by_cases hSmall : ‖v‖ ≤ 1
    · have hDer : ‖f (x + v) - f x‖ ≤ B * ‖v‖ := by
        simpa only [add_sub_cancel_left] using
          (convex_univ : Convex ℝ (univ : Set Vec3)).norm_image_sub_le_of_norm_fderiv_le
            (fun y _ => hf y) (fun y _ => hFDeriv y) (mem_univ x) (mem_univ (x + v))
      have hsqrt : ‖v‖ ≤ Real.sqrt ‖v‖ :=
        Real.le_sqrt_of_sq_le (by
          simpa only [pow_two, mul_one] using mul_le_mul_of_nonneg_left hSmall (norm_nonneg v))
      exact hDer.trans (mul_le_mul (by linarith only [hA]) hsqrt (norm_nonneg v) hK)
    · have hsqrt : 1 ≤ Real.sqrt ‖v‖ := by
        simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt (le_of_not_ge hSmall)
      calc
        ‖f (x + v) - f x‖ ≤ ‖f (x + v)‖ + ‖f x‖ := norm_sub_le _ _
        _ ≤ A + A := add_le_add (hSup _) (hSup _)
        _ = 2 * A * 1 := by ring
        _ ≤ (2 * A + B) * Real.sqrt ‖v‖ :=
          mul_le_mul (le_add_of_nonneg_right hB) hsqrt zero_le_one hK
  have hQuot (p : Vec3 × Vec3) : spatialHolderHalfQuotient f p ≤ 2 * A + B := by
    obtain ⟨x, v⟩ := p
    by_cases hv : v = 0
    · simpa only [spatialHolderHalfQuotient, hv, add_zero, sub_self, norm_zero, zero_div] using hK
    · exact (div_le_iff₀ (Real.sqrt_pos_of_pos (norm_pos_iff.mpr hv))).mpr (hIncrement x v)
  refine ⟨(spatialHolderHalf_zero_iff f).2 ⟨hf.continuous,
    ⟨A, forall_mem_range.mpr hSup⟩, ⟨2 * A + B, forall_mem_range.mpr hQuot⟩⟩, ?_⟩
  rw [spatialHolderHalfNorm_zero_eq]
  exact (add_le_add (ciSup_le hSup) (ciSup_le hQuot)).trans_eq (by ring)

/-- The fixed torus Leray projection admits a pointwise bound in terms of a
spatial supremum and a supremum of the Fréchet derivative. If the vector field `f` on `ℝ³` is
differentiable and periodic, with `‖f x‖ ≤ A` and `‖fderiv ℝ f x‖ ≤ B` for all `x`, then at
every point `‖periodicLerayHolderLift f x‖ ≤ (√2 * ‖endpointStrongSpatialLeray‖) * (3 * A + B)`.
With the Bernstein inequality for fields of bounded frequency, this bounds the Leray projection
in the formula for the time derivatives of a stage velocity
(`Euler.Torus.Terminal.ParentTime`). The proof passes to the torus, where `f` is a half-Hölder
field of norm at most `√2 * (3 * A + B)`, applies the bounded operator, and evaluates at the
point. -/
theorem norm_periodicLerayHolderLift_le_sup_and_fderiv {f : Vec3 → Vec3}
    (hf : Differentiable ℝ f) (hper : SpatiallyPeriodic f)
    {A B : ℝ} (hSup : ∀ x, ‖f x‖ ≤ A) (hFDeriv : ∀ x, ‖fderiv ℝ f x‖ ≤ B)
    (x : Vec3) :
    ‖periodicLerayHolderLift f x‖ ≤
      (Real.sqrt 2 * ‖endpointStrongSpatialLeray‖) * (3 * A + B) := by
  obtain ⟨hHolder, hNorm⟩ := spatialHolderHalf_zero_of_uniform_value_and_fderiv hf hSup hFDeriv
  obtain ⟨u, hU, hNormU⟩ := exists_halfHolder_of_spatialHolderHalf_zero hper hHolder
  rw [← funext hU, periodicLerayHolderLift_pullback]
  calc
    _ ≤ ‖endpointStrongSpatialLeray u‖ :=
      ((HalfHolder.norm_le_iff (norm_nonneg (endpointStrongSpatialLeray u))).mp le_rfl).1 (toUnitTorus x)
    _ ≤ ‖endpointStrongSpatialLeray‖ * ‖u‖ := endpointStrongSpatialLeray.le_opNorm u
    _ ≤ ‖endpointStrongSpatialLeray‖ * (Real.sqrt 2 * (3 * A + B)) :=
      mul_le_mul_of_nonneg_left (hNormU.trans (mul_le_mul_of_nonneg_left hNorm (Real.sqrt_nonneg 2)))
        (norm_nonneg endpointStrongSpatialLeray)
    _ = _ := by ring

end TorusEuler
