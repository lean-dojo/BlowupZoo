/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
import NavierStokes.Experiments.Axisymmetry
import NavierStokes.Quantitative.ForceThreshold
import Questions.NavierStokes

/-!
# The mean of the angular component on a circle: lower bounds for every `C¹` pressure

## Motivation

Question `truncation` (Hou's fourth question), thought experiment `truncate`: can another
pressure give the base velocity `u_B` of Proposition 5.5, the flow of the construction without
its waves and corrections, a force in a Lebesgue class? Another pressure changes the
Navier-Stokes residual by a gradient. This module proves what a gradient cannot change, for
every velocity field and every viscosity. On a horizontal circle about the vertical axis the
mean of the angular component of the residual is the same for all pressures whose space slices
are `C¹` on the circle. Hence a lower bound for the angular component with one such pressure,
or for its negative, gives a lower bound for the integral of the `a`-th power of the norm of
the residual with every other one, for `a ≥ 1`. This holds on the circle and on every
measurable set of `ℝ³` that is invariant under the rotations about the axis.
`NavierStokes.Experiments.Circulation` applies it to `u_B`.

## The idea

The curl does not see the pressure. On a horizontal circle about the vertical axis the angular
component of a gradient is the derivative of the function along the circle divided by the
radius, so its mean over the circle is zero. Hence the mean over the circle of the angular
component of the residual does not depend on the pressure (`integral_fderiv_frame`,
`integral_angular_residual_eq`).

The lower bounds use Jensen's inequality. Let `s = ±1`, and let `s` times the angular
component of the residual with a pressure `p₀` be at least `L` on a circle of radius `r`. With
another pressure `p` the residual changes by the gradient of `p - p₀`. So `s` times its
angular component is at least `L + s ∂_θ (p - p₀) / r`, where `∂_θ` is the derivative along
the circle with respect to the angle. This function has mean `L` on the circle, and the
angular component is at most the norm of the residual. By Jensen's inequality for `a ≥ 1`
(`rpow_mul_measure_univ_le_lintegral`, `lintegral_circle_ge`) the integral over the circle of
the `a`-th power of the norm is at least `2π (max L 0) ^ a` (`lintegral_circle_residual_ge`).
On a measurable set that is invariant under the rotations, the average over the rotations
(`lintegral_lintegral_frame`: Lebesgue measure is invariant, Tonelli's theorem) turns the
bounds on the circles into a bound for the integral over the set
(`lintegral_ge_of_angular_ge`, `lintegral_residual_ge`). The rings `ring lo hi w` are such
sets (`measurableSet_ring`, `frame_mem_ring`).

## Main results

The declarations of this module are in the namespace `NavierStokes.Experiments.Circulation`.
`frame θ` is the rotation by `θ` about the vertical axis, `angular x V` is the component of `V`
along the angular unit vector at `x` (zero on the axis), and `ring lo hi w` is the set
`lo ≤ r² / 2 ≤ hi`, `|z| ≤ w`. `R(u, p)` is the Navier-Stokes residual. The circle through `x`
is the set of the points `frame θ x`, and an integral over a circle is an integral over the
angle `θ`. At a point `y`, `r` is the distance from the vertical axis and `∂_θ P` is the
derivative of `P` in the direction `(-y₁, y₀, 0)` of the circle through `y`.

* **definition** `NavierStokes.Experiments.Circulation.angular`: `angular x V` is
  `(-x₁ V₀ + x₀ V₁) / r`. On the axis, where `r = 0`, the value is zero.
* **definition** `NavierStokes.Experiments.Circulation.ring`: the set of the points of `ℝ³` with
  `lo ≤ r² / 2 ≤ hi` and `|z| ≤ w`. It is measurable and invariant under the rotations
  (`measurableSet_ring`, `frame_mem_ring`).
* **general lemma** `NavierStokes.Experiments.Circulation.integral_fderiv_frame`: the
  circulation of a gradient vanishes. For every function `P` on `ℝ³` that is `C¹` at the points
  of a circle, the integral of `∂_θ P` over the circle is zero.
* **general lemma** `NavierStokes.Experiments.Circulation.integral_angular_residual_eq`: for every
  velocity field `u` and every viscosity, the integral over a circle of the angular component
  of `R(u, p)` is the same for two pressures with `C¹` slices on the circle.
* **general lemma** `NavierStokes.Experiments.Circulation.lintegral_frame`,
  `lintegral_lintegral_frame`: Lebesgue measure on `ℝ³` is invariant under the rotations. For
  every measurable function `G` on `ℝ³` with values in `[0, ∞]` the integral over `x ∈ ℝ³` of
  the integral of `G` over the circle through `x` is `2π` times the integral of `G`.
* **general lemma** `NavierStokes.Experiments.Circulation.rpow_mul_measure_univ_le_lintegral`,
  `lintegral_circle_ge`: Jensen's inequality for the power `a ≥ 1`. For a finite measure `μ`
  and an integrable real function `f` with `∫ f ≥ L μ(univ)`, the integral of `(max f 0) ^ a`
  is at least `(max L 0) ^ a μ(univ)`. On a circle, for every function `P` that is `C¹` at its
  points and all real `L` and `s`, the integral of `(max (L + s ∂_θ P / r) 0) ^ a` is at least
  `2π (max L 0) ^ a`.
* **general lemma** `NavierStokes.Experiments.Circulation.lintegral_ge_of_angular_ge`: let `A` be
  a measurable set that is invariant under the rotations, `P` a function that is `C¹` at the
  points of `A`, and `V`, `W` vector fields whose angular components differ on `A` by
  `∂_θ P / r`. If `s = ±1` and `s` times the angular component of `W` is at least `L` on `A`,
  then for `a ≥ 1` the integral of `‖V‖ ^ a` over `A` is at least `(max L 0) ^ a` times the
  volume of `A`. No regularity of `V` or `W` is assumed.
* **general lemma** `NavierStokes.Experiments.Circulation.lintegral_circle_residual_ge`,
  `lintegral_residual_ge`: for every velocity field `u`, every viscosity and every time `t`,
  let the space slices at the time `t` of the pressures `p₀` and `p` be `C¹` on a circle, or
  on a measurable set `A` that is invariant under the rotations, and let `s` times the angular
  component of `R(u, p₀)` be at least `L` there, `s = ±1`. Then for `a ≥ 1` the integral of
  `‖R(u, p)‖ ^ a` over the circle is at least `2π (max L 0) ^ a`, and the integral over `A` is
  at least `(max L 0) ^ a` times the volume of `A`.
* **general lemma** `NavierStokes.Experiments.Circulation.exists_ring_subset`: for `κ ≥ 0`,
  `D > 0` and every neighbourhood `U` of the point `(1, 0)` of space-time, the rings with
  `r² / 2 ≤ κ (1 - t)` and `|z| ≤ c₂ (1 - t) ^ D` at the time `t` lie in `U` for `t < 1` close
  to one.

## Relations

Earlier results used: `NavierStokes.PhysicalCurlCovariance.frame_periodic` (the rotation
`frame θ` has the period `2π` in `θ`) in `integral_fderiv_frame`,
`NavierStokes.Experiments.Axisymmetry.frameEquiv` (a rotation as a linear isometry of `ℝ³`) in
`lintegral_frame`, and `NavierStokes.ForceClass.exists_boxAt_subset` (boxes that shrink to the
point `(1, 0)`) in `exists_ring_subset`.

Corollaries inside the module: `integral_angular_pressureGradient` follows from
`integral_fderiv_frame` for a space slice of the pressure, and `integral_angular_residual_eq`
follows from it. `lintegral_circle_residual_ge` and `lintegral_residual_ge` are
`lintegral_circle_ge` and `lintegral_ge_of_angular_ge` for two residuals.

Used later: `NavierStokes.Experiments.Circulation` states its theorems with `angular` and
`ring` of this module. It uses `angular_add` and `abs_angular_le` in
`exists_region_angular_ge`; `ring_subset_box` in `exists_ring_angular_ge`;
`integral_angular_residual_eq`, `continuous_angular_frame`, `frame_mem_ring` and
`lintegral_circle_residual_ge` in `exists_circle_ge`; `lintegral_residual_ge`,
`measurableSet_ring` and `frame_mem_ring` in `exists_slice_ge`; and `exists_ring_subset` in
`lintegral_slice_residual_eq_top` and `lintegral_rpow_slice_residual_eq_top`.

## What stays open

* No flow is treated in this module. `lintegral_circle_residual_ge` and `lintegral_residual_ge`
  assume a lower bound for the angular component of the residual with one pressure, and the
  module proves such a bound for no velocity field. `NavierStokes.Experiments.Circulation`
  proves one for the base velocity `u_B` with its pressure `p_B`, on a full true cone.
* Nothing for a pressure whose space slice is not `C¹` at the points of the circle or of the
  set, for instance a pressure that is only weakly differentiable. Each statement about a
  pressure is at one time, and nothing is assumed about its dependence on time.
* The bounds for the integrals of the powers of the residual are bounds from below, for the
  exponents `a ≥ 1` only. No bound from above is proved.
* The integrals of the powers are lower integrals. No measurability of the residual is
  assumed, and none is proved.

## References

* OpenAI, *Finite time blowup for Navier-Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Proposition 5.5: the base velocity `u_B` of the question.
-/

noncomputable section

open Set Filter MeasureTheory
open scoped Topology ENNReal

namespace NavierStokes.Experiments.Circulation

open ProblemStatement SlowBorelBase AnnularSlowBase CorrectionInitialization AxisymmetricFields
open CylindricalResidual (frame frame_apply frame_inverse frame_inverse' connection
  connection_apply)
open AxisymmetricCore (norm_frame radialEnergy_frame)
open AxisymmetricResidual (pack pack_zero pack_one pack_two)

open CriticalNorms (box widths boxAt abs_sub_le_of_mem_boxAt)

open NavierStokes.BaseForce (pressureGradient_apply)

/-! ### Rotations about the vertical axis -/

/-- The third coordinate does not change under a rotation about the vertical axis. -/
theorem frame_two (θ : ℝ) (x : ℝ^3) : frame θ x 2 = x 2 := by
  rw [frame_apply, pack_two]

/-- When the angle varies, the point `frame θ x` moves with the velocity
`connection (frame θ x)`, the vector `(-y₁, y₀, 0)` at `y = frame θ x`. -/
theorem hasDerivAt_frame (x : ℝ^3) (θ : ℝ) :
    HasDerivAt (fun φ : ℝ ↦ frame φ x) (connection (frame θ x)) θ := by
  have hc := ((Real.hasDerivAt_cos θ).sub_const 0).smul_const (pack (x 0) (x 1) 0)
  have hs := (Real.hasDerivAt_sin θ).smul_const (pack (-x 1) (x 0) 0)
  have h := (hc.add hs).add (hasDerivAt_const θ (pack 0 0 (x 2)))
  have hfun : (fun φ : ℝ ↦ frame φ x) = fun φ : ℝ ↦
      (Real.cos φ - 0) • pack (x 0) (x 1) 0 + Real.sin φ • pack (-x 1) (x 0) 0 +
        pack 0 0 (x 2) := by
    funext φ
    rw [frame_apply]
    unfold pack
    module
  have he : -Real.sin θ • pack (x 0) (x 1) 0 + Real.cos θ • pack (-x 1) (x 0) 0 + 0 =
      connection (frame θ x) := by
    rw [connection_apply, frame_apply, pack_zero, pack_one]
    unfold pack
    module
  rw [hfun]
  exact h.congr_deriv he

/-- The rotated point depends continuously on the angle and the point. -/
theorem continuous_frame : Continuous fun z : ℝ^3 × ℝ ↦ frame z.2 z.1 := by
  have hfun : (fun z : ℝ^3 × ℝ ↦ frame z.2 z.1) = fun z : ℝ^3 × ℝ ↦
      pack (Real.cos z.2 * z.1 0 - Real.sin z.2 * z.1 1)
        (Real.sin z.2 * z.1 0 + Real.cos z.2 * z.1 1) (z.1 2) :=
    funext fun z ↦ frame_apply z.2 z.1
  rw [hfun]
  unfold pack
  fun_prop

/-! ### The circulation of a gradient -/

/-- Along the circle through `x` the derivative of a `C¹` function in the direction of the
circle is continuous in the angle. -/
theorem continuous_fderiv_frame (P : ℝ^3 → ℝ) (x : ℝ^3)
    (hP : ∀ θ : ℝ, ContDiffAt ℝ 1 P (frame θ x)) :
    Continuous fun θ : ℝ ↦ fderiv ℝ P (frame θ x) (connection (frame θ x)) := by
  refine continuous_iff_continuousAt.2 fun θ ↦ ?_
  have h1 : ContinuousAt (fun φ : ℝ ↦ frame φ x) θ := (hasDerivAt_frame x θ).continuousAt
  have h2 : ContinuousAt (fun φ : ℝ ↦ fderiv ℝ P (frame φ x)) θ :=
    ContinuousAt.comp (g := fderiv ℝ P) ((hP θ).continuousAt_fderiv one_ne_zero) h1
  exact h2.clm_apply (connection.continuous.continuousAt.comp h1)

/-- **The circulation of a gradient vanishes.** Let `P` be a function on `ℝ³` that is `C¹` at
every point `frame θ x` of the horizontal circle about the vertical axis through `x`. Then the
integral over `θ ∈ [0, 2π]` of the derivative of `P` at `frame θ x` in the direction
`connection (frame θ x)` of the circle is zero: it is the derivative of the periodic function
`θ ↦ P (frame θ x)` (`PhysicalCurlCovariance.frame_periodic`). -/
theorem integral_fderiv_frame (P : ℝ^3 → ℝ) (x : ℝ^3)
    (hP : ∀ θ : ℝ, ContDiffAt ℝ 1 P (frame θ x)) :
    ∫ θ in (0 : ℝ)..2 * Real.pi, fderiv ℝ P (frame θ x) (connection (frame θ x)) = 0 := by
  have hder : ∀ θ : ℝ, HasDerivAt (fun φ : ℝ ↦ P (frame φ x))
      (fderiv ℝ P (frame θ x) (connection (frame θ x))) θ := fun θ ↦
    ((hP θ).differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt θ (hasDerivAt_frame x θ)
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ ↦ hder θ)
    ((continuous_fderiv_frame P x hP).intervalIntegrable 0 (2 * Real.pi))
  have h2 : frame (2 * Real.pi) = frame 0 := by
    simpa only [zero_add] using PhysicalCurlCovariance.frame_periodic 0
  rw [h, h2, sub_self]

/-! ### The angular component at a point -/

/-- The component of the vector `V` along the angular unit vector `(-x₁, x₀, 0) / r` at the
point `x`, with `r = √(x₀² + x₁²)` the distance of `x` from the vertical axis. On the axis the
value is zero (division by zero). -/
def angular (x V : ℝ^3) : ℝ := (-x 1 * V 0 + x 0 * V 1) / Real.sqrt (2 * radialEnergy x)

/-- The angular component is additive in the vector. -/
theorem angular_add (x U V : ℝ^3) : angular x (U + V) = angular x U + angular x V := by
  simp only [angular, PiLp.add_apply]
  ring

/-- The angular component of a vector is at most its norm in absolute value. -/
theorem abs_angular_le (x V : ℝ^3) : |angular x V| ≤ ‖V‖ := by
  rcases (Real.sqrt_nonneg (2 * radialEnergy x)).eq_or_lt with h0 | hρ
  · rw [angular, ← h0, div_zero, abs_zero]
    exact norm_nonneg V
  · have hρ2 : Real.sqrt (2 * radialEnergy x) ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
      rw [Real.sq_sqrt (Real.sqrt_pos.1 hρ).le]
      unfold radialEnergy
      ring
    have hV : ‖V‖ ^ 2 = V 0 ^ 2 + V 1 ^ 2 + V 2 ^ 2 := by
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg _),
        Fin.sum_univ_three]
      simp only [Real.norm_eq_abs, sq_abs]
    rw [angular, abs_div, abs_of_pos hρ, div_le_iff₀ hρ]
    refine abs_le_of_sq_le_sq ?_ (mul_nonneg (norm_nonneg V) hρ.le)
    rw [mul_pow, hV, hρ2]
    nlinarith [sq_nonneg (x 0 * V 0 + x 1 * V 1),
      mul_nonneg (sq_nonneg (V 2)) (add_nonneg (sq_nonneg (x 0)) (sq_nonneg (x 1)))]

/-- The angular component of the pressure gradient at `x` is the derivative of the pressure in
the direction `connection x = (-x₁, x₀, 0)`, divided by the distance from the axis. -/
theorem angular_pressureGradient (p : PressureField) (t : ℝ) (x : ℝ^3) :
    angular x (pressureGradient p t x) =
      fderiv ℝ (fun y : ℝ^3 ↦ p (t, y)) x (connection x) / Real.sqrt (2 * radialEnergy x) := by
  have hv : connection x = (-x 1) • coordinateVector 0 + x 0 • coordinateVector 1 := by
    rw [connection_apply, pack, zero_smul, add_zero]
  rw [angular, pressureGradient_apply, pressureGradient_apply, hv, map_add, map_smul, map_smul,
    smul_eq_mul, smul_eq_mul]

/-! ### The mean of the angular component on a circle -/

/-- Along the circle through `x` the angular component of the pressure gradient is continuous
in the angle, when the space slice of the pressure is `C¹` at the points of the circle. -/
theorem continuous_angular_pressureGradient (p : PressureField) (t : ℝ) (x : ℝ^3)
    (hp : ∀ θ : ℝ, ContDiffAt ℝ 1 (fun y : ℝ^3 ↦ p (t, y)) (frame θ x)) :
    Continuous fun θ : ℝ ↦ angular (frame θ x) (pressureGradient p t (frame θ x)) := by
  simp only [angular_pressureGradient, radialEnergy_frame]
  exact (continuous_fderiv_frame _ x hp).div_const _

/-- **The pressure gradient has no mean angular component on a circle.** Let the space slice
`y ↦ p (t, y)` of the pressure be `C¹` at every point `frame θ x` of the horizontal circle about
the vertical axis through `x`. Then the integral over `θ ∈ [0, 2π]` of the angular component of
the pressure gradient at `frame θ x` is zero. -/
theorem integral_angular_pressureGradient (p : PressureField) (t : ℝ) (x : ℝ^3)
    (hp : ∀ θ : ℝ, ContDiffAt ℝ 1 (fun y : ℝ^3 ↦ p (t, y)) (frame θ x)) :
    ∫ θ in (0 : ℝ)..2 * Real.pi, angular (frame θ x) (pressureGradient p t (frame θ x)) = 0 := by
  simp only [angular_pressureGradient, radialEnergy_frame]
  rw [intervalIntegral.integral_div, integral_fderiv_frame _ x hp, zero_div]

/-- Adding a function with integral zero does not change an interval integral, also when the
other function is not integrable (then both integrals are zero by convention). -/
private theorem integral_add_of_integral_eq_zero {f g : ℝ → ℝ} {a b : ℝ}
    (hg : IntervalIntegrable g volume a b) (h0 : ∫ θ in a..b, g θ = 0) :
    ∫ θ in a..b, (f θ + g θ) = ∫ θ in a..b, f θ := by
  by_cases hf : IntervalIntegrable f volume a b
  · rw [intervalIntegral.integral_add hf hg, h0, add_zero]
  · rw [intervalIntegral.integral_undef hf, intervalIntegral.integral_undef]
    intro h
    have h' := h.sub hg
    simp only [add_sub_cancel_right] at h'
    exact hf h'

/-- **The mean angular component on a circle does not depend on the pressure.** Let `N` be any
vector field on `ℝ³` and let the space slices at the time `t` of two pressures `p` and `p'` be
`C¹` at every point `frame θ x` of the horizontal circle about the vertical axis through `x`.
Then the integral over `θ ∈ [0, 2π]` of the angular component of `N + ∇p` at `frame θ x` equals
that of `N + ∇p'`. Nothing is assumed about `N`: if the angular component of `N + ∇p'` is not
interval integrable along the circle, both integrals are zero by convention. -/
theorem integral_angular_add_pressureGradient (N : ℝ^3 → ℝ^3) (p p' : PressureField) (t : ℝ)
    (x : ℝ^3) (hp : ∀ θ : ℝ, ContDiffAt ℝ 1 (fun y : ℝ^3 ↦ p (t, y)) (frame θ x))
    (hp' : ∀ θ : ℝ, ContDiffAt ℝ 1 (fun y : ℝ^3 ↦ p' (t, y)) (frame θ x)) :
    ∫ θ in (0 : ℝ)..2 * Real.pi,
        angular (frame θ x) (N (frame θ x) + pressureGradient p t (frame θ x)) =
      ∫ θ in (0 : ℝ)..2 * Real.pi,
        angular (frame θ x) (N (frame θ x) + pressureGradient p' t (frame θ x)) := by
  have hc := continuous_angular_pressureGradient p t x hp
  have hc' := continuous_angular_pressureGradient p' t x hp'
  have h0 : ∫ θ in (0 : ℝ)..2 * Real.pi,
      (angular (frame θ x) (pressureGradient p t (frame θ x)) -
        angular (frame θ x) (pressureGradient p' t (frame θ x))) = 0 := by
    rw [intervalIntegral.integral_sub (hc.intervalIntegrable _ _) (hc'.intervalIntegrable _ _),
      integral_angular_pressureGradient p t x hp, integral_angular_pressureGradient p' t x hp',
      sub_zero]
  rw [← integral_add_of_integral_eq_zero
    (f := fun θ ↦ angular (frame θ x) (N (frame θ x) + pressureGradient p' t (frame θ x)))
    (g := fun θ ↦ angular (frame θ x) (pressureGradient p t (frame θ x)) -
      angular (frame θ x) (pressureGradient p' t (frame θ x)))
    ((hc.sub hc').intervalIntegrable _ _) h0]
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  simp only [angular_add]
  ring

/-- **The mean angular component of the residual on a circle does not depend on the pressure.**
For every viscosity `ν`, every velocity field `u`, every time `t` and every point `x`: if the
space slices at the time `t` of the pressures `p` and `p'` are `C¹` at every point `frame θ x`
of the horizontal circle about the vertical axis through `x`, then the integrals over
`θ ∈ [0, 2π]` of the angular component of the Navier-Stokes residual of `(u, p)` and of
`(u, p')` at `frame θ x` are equal. Nothing is assumed about `u`; if the angular component is
not interval integrable along the circle, both integrals are zero by convention.
Why it matters: a bound for this mean with one pressure holds with every pressure
(`exists_circle_ge`). Proof idea: the two residuals differ by a pressure gradient, whose
angular component has mean zero on the circle (`integral_angular_add_pressureGradient`). -/
@[answers truncation : lemma]
theorem integral_angular_residual_eq (ν : ℝ) (u : VelocityField) (p p' : PressureField) (t : ℝ)
    (x : ℝ^3) (hp : ∀ θ : ℝ, ContDiffAt ℝ 1 (fun y : ℝ^3 ↦ p (t, y)) (frame θ x))
    (hp' : ∀ θ : ℝ, ContDiffAt ℝ 1 (fun y : ℝ^3 ↦ p' (t, y)) (frame θ x)) :
    ∫ θ in (0 : ℝ)..2 * Real.pi, angular (frame θ x)
        (NavierStokesR3.ProblemStatement.navierStokesResidual ν u p t (frame θ x)) =
      ∫ θ in (0 : ℝ)..2 * Real.pi, angular (frame θ x)
        (NavierStokesR3.ProblemStatement.navierStokesResidual ν u p' t (frame θ x)) :=
  integral_angular_add_pressureGradient
    (fun y ↦ temporalDerivative u t y + advection u t y - ν • spatialLaplacian u t y) p p' t x
    hp hp'

/-- Along the circle through `x` the angular component of a continuous vector field is
continuous in the angle. -/
theorem continuous_angular_frame {R : ℝ^3 → ℝ^3} (hR : Continuous R) (x : ℝ^3) :
    Continuous fun θ : ℝ ↦ angular (frame θ x) (R (frame θ x)) := by
  have hfr : Continuous fun θ : ℝ ↦ frame θ x :=
    continuous_iff_continuousAt.2 fun θ ↦ (hasDerivAt_frame x θ).continuousAt
  have hc : Continuous fun y : ℝ^3 ↦
      (-y 1 * R y 0 + y 0 * R y 1) / Real.sqrt (2 * radialEnergy x) := by fun_prop
  have hfun : (fun θ : ℝ ↦ angular (frame θ x) (R (frame θ x))) =
      (fun y : ℝ^3 ↦ (-y 1 * R y 0 + y 0 * R y 1) / Real.sqrt (2 * radialEnergy x)) ∘
        fun θ : ℝ ↦ frame θ x := by
    funext θ
    simp only [angular, radialEnergy_frame, Function.comp_apply]
  rw [hfun]
  exact hc.comp hfr

/-! ### The average over the rotations -/

/-- **Lebesgue measure is invariant under the rotations about the vertical axis.** For every
function `G` on `ℝ³` with values in `[0, ∞]` and every angle `θ` the lower integrals of
`x ↦ G (frame θ x)` and of `G` are equal. No measurability is assumed. -/
theorem lintegral_frame (θ : ℝ) (G : ℝ^3 → ℝ≥0∞) : ∫⁻ x, G (frame θ x) = ∫⁻ x, G x :=
  (Axisymmetry.frameEquiv θ).measurePreserving.lintegral_comp_emb
    (Axisymmetry.frameEquiv θ).toHomeomorph.measurableEmbedding G

/-- **The average over the rotations.** For a measurable function `G` on `ℝ³` with values in
`[0, ∞]` the integral over `ℝ³` of the integral of `G` over the circle `θ ↦ frame θ x`,
`0 < θ ≤ 2π`, is `2π` times the integral of `G` (Tonelli's theorem and the invariance of
Lebesgue measure under rotations). -/
theorem lintegral_lintegral_frame {G : ℝ^3 → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ x, ∫⁻ θ in Ioc (0 : ℝ) (2 * Real.pi), G (frame θ x) =
      ENNReal.ofReal (2 * Real.pi) * ∫⁻ x, G x := by
  have hm : Measurable (Function.uncurry fun (x : ℝ^3) (θ : ℝ) ↦ G (frame θ x)) :=
    hG.comp continuous_frame.measurable
  rw [lintegral_lintegral_swap hm.aemeasurable]
  simp only [lintegral_frame]
  rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero, mul_comm]

/-! ### Jensen's inequality for a power -/

/-- The integral of a real function is at most the lower integral of its positive part. -/
private theorem ofReal_integral_le_lintegral {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {g : α → ℝ} (hg : Integrable g μ) :
    ENNReal.ofReal (∫ y, g y ∂μ) ≤ ∫⁻ y, ENNReal.ofReal (g y) ∂μ := by
  have h1 : ∫ y, g y ∂μ ≤ ∫ y, max (g y) 0 ∂μ :=
    integral_mono hg hg.pos_part fun y ↦ le_max_left _ _
  refine (ENNReal.ofReal_le_ofReal h1).trans ?_
  rw [ofReal_integral_eq_lintegral_ofReal hg.pos_part
    (Eventually.of_forall fun y ↦ le_max_right _ _)]
  refine lintegral_mono fun y ↦ ?_
  rcases le_total 0 (g y) with h | h
  · rw [max_eq_left h]
  · rw [max_eq_right h, ENNReal.ofReal_zero]
    exact zero_le

/-- The tangent line of `y ↦ y ^ a` at `L > 0` lies below the function on `[0, ∞)`, for
`a ≥ 1`, and is negative on `(-∞, 0)`. -/
private theorem ofReal_tangent_le {L a : ℝ} (hL : 0 < L) (ha : 1 ≤ a) (y : ℝ) :
    ENNReal.ofReal (L ^ (a - 1) * L - a * L ^ (a - 1) * L + a * L ^ (a - 1) * y) ≤
      ENNReal.ofReal y ^ a := by
  have ha0 : 0 < a := zero_lt_one.trans_le ha
  have hP : 0 < L ^ (a - 1) := Real.rpow_pos_of_pos hL _
  generalize hPdef : L ^ (a - 1) = P at hP
  rcases le_or_gt 0 y with hy | hy
  · rw [ENNReal.ofReal_rpow_of_nonneg hy ha0.le]
    refine ENNReal.ofReal_le_ofReal ?_
    have hb := one_add_mul_self_le_rpow_one_add (s := y / L - 1)
      (by linarith [div_nonneg hy hL.le]) ha
    rw [add_sub_cancel, Real.div_rpow hy hL.le] at hb
    have hLa : L ^ a = P * L := by
      rw [← hPdef, Real.rpow_sub_one hL.ne', div_mul_cancel₀ _ hL.ne']
    rw [hLa, le_div_iff₀ (mul_pos hP hL)] at hb
    have he : (1 + a * (y / L - 1)) * (P * L) = P * L - a * P * L + a * P * y := by
      field_simp
      ring
    linarith
  · rw [ENNReal.ofReal_of_nonpos]
    · exact zero_le
    · have h1 : P * L - a * P * L ≤ 0 := by
        have h := mul_nonneg (mul_nonneg hP.le hL.le) (sub_nonneg.2 ha)
        linarith
      have h2 : a * P * y ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (mul_nonneg ha0.le hP.le) hy.le
      linarith

/-- **Jensen's inequality for a power, with a lower bound for the mean.** Let `μ` be a finite
measure, `f` an integrable real function, `a ≥ 1`, and let the integral of `f` be at least
`L μ(univ)`. Then the lower integral of `(max (f y) 0) ^ a` is at least `(max L 0) ^ a μ(univ)`
(the statement has `ENNReal.ofReal`, which is zero on negative numbers). -/
theorem rpow_mul_measure_univ_le_lintegral {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {f : α → ℝ} (hf : Integrable f μ) {a : ℝ} (ha : 1 ≤ a) {L : ℝ}
    (hL : L * μ.real univ ≤ ∫ y, f y ∂μ) :
    ENNReal.ofReal L ^ a * μ univ ≤ ∫⁻ y, ENNReal.ofReal (f y) ^ a ∂μ := by
  have ha0 : 0 < a := zero_lt_one.trans_le ha
  rcases le_or_gt L 0 with hL0 | hL0
  · rw [ENNReal.ofReal_of_nonpos hL0, ENNReal.zero_rpow_of_pos ha0, zero_mul]
    exact zero_le
  have hP : 0 < L ^ (a - 1) := Real.rpow_pos_of_pos hL0 _
  have hLa : L ^ a = L ^ (a - 1) * L := by
    rw [Real.rpow_sub_one hL0.ne', div_mul_cancel₀ _ hL0.ne']
  have hint : Integrable
      (fun y ↦ L ^ (a - 1) * L - a * L ^ (a - 1) * L + a * L ^ (a - 1) * f y) μ :=
    (integrable_const _).add (hf.const_mul _)
  have hval : ∫ y, (L ^ (a - 1) * L - a * L ^ (a - 1) * L + a * L ^ (a - 1) * f y) ∂μ =
      (L ^ (a - 1) * L - a * L ^ (a - 1) * L) * μ.real univ +
        a * L ^ (a - 1) * ∫ y, f y ∂μ := by
    rw [integral_add (integrable_const _) (hf.const_mul _), integral_const, integral_const_mul,
      smul_eq_mul, mul_comm (μ.real univ)]
  calc ENNReal.ofReal L ^ a * μ univ
      = ENNReal.ofReal (L ^ (a - 1) * L * μ.real univ) := by
        rw [ENNReal.ofReal_rpow_of_pos hL0, hLa, ← ofReal_measureReal (μ := μ) (s := univ),
          ← ENNReal.ofReal_mul (mul_pos hP hL0).le]
    _ ≤ ENNReal.ofReal
          (∫ y, (L ^ (a - 1) * L - a * L ^ (a - 1) * L + a * L ^ (a - 1) * f y) ∂μ) := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [hval]
        have h := mul_le_mul_of_nonneg_left hL (mul_nonneg ha0.le hP.le)
        linarith
    _ ≤ ∫⁻ y, ENNReal.ofReal
          (L ^ (a - 1) * L - a * L ^ (a - 1) * L + a * L ^ (a - 1) * f y) ∂μ :=
        ofReal_integral_le_lintegral hint
    _ ≤ ∫⁻ y, ENNReal.ofReal (f y) ^ a ∂μ :=
        lintegral_mono fun y ↦ ofReal_tangent_le hL0 ha (f y)

/-- **Jensen's inequality on a circle.** Let `P` be `C¹` at every point `frame θ x` of the
horizontal circle about the vertical axis through `x`, let `L` and `s` be real numbers and
`a ≥ 1`. The function `θ ↦ L + s ∂_θ P / r` on the circle, with `∂_θ P` the derivative of `P` in
the direction `connection (frame θ x)` and `r` the distance of `x` from the axis, has mean `L`.
So the integral over `0 < θ ≤ 2π` of the `a`-th power of its positive part is at least
`2π (max L 0) ^ a`. -/
theorem lintegral_circle_ge (P : ℝ^3 → ℝ) (x : ℝ^3)
    (hP : ∀ θ : ℝ, ContDiffAt ℝ 1 P (frame θ x)) (L s : ℝ) {a : ℝ} (ha : 1 ≤ a) :
    ENNReal.ofReal (2 * Real.pi) * ENNReal.ofReal L ^ a ≤
      ∫⁻ θ in Ioc (0 : ℝ) (2 * Real.pi), ENNReal.ofReal (L + s *
        (fderiv ℝ P (frame θ x) (connection (frame θ x)) /
          Real.sqrt (2 * radialEnergy x))) ^ a := by
  have hc2 : Continuous fun θ : ℝ ↦ s *
      (fderiv ℝ P (frame θ x) (connection (frame θ x)) / Real.sqrt (2 * radialEnergy x)) :=
    continuous_const.mul ((continuous_fderiv_frame P x hP).div_const _)
  have hfc : Continuous fun θ : ℝ ↦ L + s *
      (fderiv ℝ P (frame θ x) (connection (frame θ x)) / Real.sqrt (2 * radialEnergy x)) :=
    continuous_const.add hc2
  have hmean : ∫ θ in Ioc (0 : ℝ) (2 * Real.pi), (L + s *
      (fderiv ℝ P (frame θ x) (connection (frame θ x)) /
        Real.sqrt (2 * radialEnergy x))) = L * (2 * Real.pi) := by
    rw [← intervalIntegral.integral_of_le Real.two_pi_pos.le,
      intervalIntegral.integral_add intervalIntegrable_const (hc2.intervalIntegrable _ _),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_div, integral_fderiv_frame P x hP, zero_div, mul_zero,
      add_zero, sub_zero, smul_eq_mul, mul_comm]
  have hJ := rpow_mul_measure_univ_le_lintegral
    (μ := volume.restrict (Ioc (0 : ℝ) (2 * Real.pi))) hfc.integrableOn_Ioc ha (L := L)
    (by rw [hmean, measureReal_restrict_apply_univ,
      Real.volume_real_Ioc_of_le Real.two_pi_pos.le, sub_zero])
  rwa [Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero, mul_comm] at hJ

/-! ### Lower bounds that do not see gradients -/

/-- If the angular components of `V` and `W` at `y` differ by `d`, `s = ±1` and
`L ≤ s * angular y W`, then `max (L + s d) 0 ≤ ‖V‖`. -/
private theorem ofReal_add_le_enorm {y V W : ℝ^3} {s L d : ℝ} (hs : |s| = 1)
    (hV : angular y V = angular y W + d) (hW : L ≤ s * angular y W) :
    ENNReal.ofReal (L + s * d) ≤ ‖V‖ₑ := by
  rw [← ofReal_norm V]
  refine ENNReal.ofReal_le_ofReal ?_
  have h3 : s * angular y V ≤ ‖V‖ := by
    have h := le_abs_self (s * angular y V)
    rw [abs_mul, hs, one_mul] at h
    exact h.trans (abs_angular_le _ _)
  rw [hV, mul_add] at h3
  linarith

/-- **A lower bound on a set that is invariant under the rotations.** Let `A` be a measurable
set of `ℝ³` that is invariant under the rotations `frame θ` about the vertical axis, let `P` be
`C¹` at every point of `A`, and let `V`, `W` be vector fields whose angular components differ on
`A` by the angular derivative of `P` (the derivative in the direction `connection x`, divided by
the distance from the axis). If `s = ±1` and `L ≤ s * angular x (W x)` on `A`, then for `a ≥ 1`
the lower integral of `‖V‖ ^ a` over `A` is at least `(max L 0) ^ a` times the volume of `A`. No
regularity of `V` or `W` is assumed. On each circle the mean of the angular derivative of `P`
is zero (`lintegral_circle_ge`); then the average over the rotations
(`lintegral_lintegral_frame`). -/
theorem lintegral_ge_of_angular_ge {V W : ℝ^3 → ℝ^3} {P : ℝ^3 → ℝ} {A : Set ℝ^3}
    {s L a : ℝ} (hA : MeasurableSet A) (hrot : ∀ x ∈ A, ∀ θ : ℝ, frame θ x ∈ A)
    (hP : ∀ x ∈ A, ContDiffAt ℝ 1 P x)
    (hV : ∀ x ∈ A, angular x (V x) =
      angular x (W x) + fderiv ℝ P x (connection x) / Real.sqrt (2 * radialEnergy x))
    (hs : |s| = 1) (hW : ∀ x ∈ A, L ≤ s * angular x (W x)) (ha : 1 ≤ a) :
    ENNReal.ofReal L ^ a * volume A ≤ ∫⁻ x in A, ‖V x‖ₑ ^ a := by
  classical
  have ha0 : 0 < a := zero_lt_one.trans_le ha
  -- the derivative along the circles, set to zero outside `A`, is measurable
  have hNc : ContinuousOn (fun x : ℝ^3 ↦ fderiv ℝ P x (connection x)) A := fun x hx ↦
    (((hP x hx).continuousAt_fderiv one_ne_zero).clm_apply
      connection.continuous.continuousAt).continuousWithinAt
  have hNm : Measurable (A.indicator fun x : ℝ^3 ↦ fderiv ℝ P x (connection x)) := by
    have h0 : ContinuousOn (0 : ℝ^3 → ℝ) Aᶜ := continuousOn_const
    have h := hNc.measurable_piecewise h0 hA
    rwa [Set.piecewise_eq_indicator] at h
  have hρ : Measurable fun x : ℝ^3 ↦ Real.sqrt (2 * radialEnergy x) := by
    unfold radialEnergy
    fun_prop
  obtain ⟨G, hGdef⟩ : ∃ G : ℝ^3 → ℝ≥0∞, G = A.indicator fun x ↦ ENNReal.ofReal
      (L + s * (A.indicator (fun x : ℝ^3 ↦ fderiv ℝ P x (connection x)) x /
        Real.sqrt (2 * radialEnergy x))) ^ a := ⟨_, rfl⟩
  have hG : Measurable G := by
    rw [hGdef]
    exact ((ENNReal.measurable_ofReal.comp
      (measurable_const.add (measurable_const.mul (hNm.div hρ)))).pow_const a).indicator hA
  -- the function `G` is below `‖V‖ ^ a` on `A` and zero outside
  have hle : ∀ x, G x ≤ A.indicator (fun x ↦ ‖V x‖ₑ ^ a) x := by
    intro x
    by_cases hx : x ∈ A
    · rw [hGdef, indicator_of_mem hx, indicator_of_mem hx, indicator_of_mem hx]
      exact ENNReal.rpow_le_rpow (ofReal_add_le_enorm hs (hV x hx) (hW x hx)) ha0.le
    · rw [hGdef, indicator_of_notMem hx]
      exact zero_le
  -- Jensen's inequality on each circle
  have hcirc : ∀ x ∈ A, ENNReal.ofReal (2 * Real.pi) * ENNReal.ofReal L ^ a ≤
      ∫⁻ θ in Ioc (0 : ℝ) (2 * Real.pi), G (frame θ x) := by
    intro x hx
    have hGf : ∀ θ : ℝ, G (frame θ x) = ENNReal.ofReal (L + s *
        (fderiv ℝ P (frame θ x) (connection (frame θ x)) /
          Real.sqrt (2 * radialEnergy x))) ^ a := by
      intro θ
      rw [hGdef, indicator_of_mem (hrot x hx θ), indicator_of_mem (hrot x hx θ),
        radialEnergy_frame]
    simp only [hGf]
    exact lintegral_circle_ge P x (fun θ ↦ hP _ (hrot x hx θ)) L s ha
  -- the average over the rotations
  rw [← ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.2 Real.two_pi_pos).ne'
    ENNReal.ofReal_ne_top]
  calc ENNReal.ofReal (2 * Real.pi) * (ENNReal.ofReal L ^ a * volume A)
      = ∫⁻ _ in A, ENNReal.ofReal (2 * Real.pi) * ENNReal.ofReal L ^ a := by
        rw [setLIntegral_const, mul_assoc]
    _ ≤ ∫⁻ x in A, ∫⁻ θ in Ioc (0 : ℝ) (2 * Real.pi), G (frame θ x) :=
        setLIntegral_mono' hA hcirc
    _ ≤ ∫⁻ x, ∫⁻ θ in Ioc (0 : ℝ) (2 * Real.pi), G (frame θ x) :=
        setLIntegral_le_lintegral _ _
    _ = ENNReal.ofReal (2 * Real.pi) * ∫⁻ x, G x := lintegral_lintegral_frame hG
    _ ≤ ENNReal.ofReal (2 * Real.pi) * ∫⁻ x in A, ‖V x‖ₑ ^ a := by
        refine mul_le_mul' le_rfl ?_
        rw [← lintegral_indicator hA]
        exact lintegral_mono hle

/-- The angular components of the residuals of one velocity with two pressures differ by the
angular derivative of the difference of the pressures. -/
private theorem angular_residual_eq (ν : ℝ) (u : VelocityField) (p p₀ : PressureField) (t : ℝ)
    (x : ℝ^3) (hp : ContDiffAt ℝ 1 (fun y : ℝ^3 ↦ p (t, y)) x)
    (hp₀ : ContDiffAt ℝ 1 (fun y : ℝ^3 ↦ p₀ (t, y)) x) :
    angular x (NavierStokesR3.ProblemStatement.navierStokesResidual ν u p t x) =
      angular x (NavierStokesR3.ProblemStatement.navierStokesResidual ν u p₀ t x) +
        fderiv ℝ (fun y : ℝ^3 ↦ p (t, y) - p₀ (t, y)) x (connection x) /
          Real.sqrt (2 * radialEnergy x) := by
  unfold NavierStokesR3.ProblemStatement.navierStokesResidual
  rw [angular_add, angular_add, angular_pressureGradient, angular_pressureGradient,
    fderiv_fun_sub (hp.differentiableAt one_ne_zero) (hp₀.differentiableAt one_ne_zero),
    sub_apply, sub_div]
  ring

/-- **From one pressure to every pressure, on a circle.** For every viscosity `ν`, velocity
field `u`, time `t` and point `x`: let the space slices at the time `t` of the pressures `p₀`
and `p` be `C¹` at every point `frame θ x` of the horizontal circle about the vertical axis
through `x`, let `s = ±1`, and let the angular component of the Navier-Stokes residual of
`(u, p₀)`, times `s`, be at least `L` on the circle. Then for `a ≥ 1` the lower integral over
`0 < θ ≤ 2π` of the `a`-th power of the norm of the residual of `(u, p)` at `frame θ x` is at
least `2π (max L 0) ^ a`. Nothing is assumed about `u`. -/
theorem lintegral_circle_residual_ge (ν : ℝ) (u : VelocityField) (p₀ p : PressureField) (t : ℝ)
    (x : ℝ^3) {s L a : ℝ} (hp₀ : ∀ θ : ℝ, ContDiffAt ℝ 1 (fun y : ℝ^3 ↦ p₀ (t, y)) (frame θ x))
    (hp : ∀ θ : ℝ, ContDiffAt ℝ 1 (fun y : ℝ^3 ↦ p (t, y)) (frame θ x)) (hs : |s| = 1)
    (hL : ∀ θ : ℝ, L ≤ s * angular (frame θ x)
      (NavierStokesR3.ProblemStatement.navierStokesResidual ν u p₀ t (frame θ x)))
    (ha : 1 ≤ a) :
    ENNReal.ofReal (2 * Real.pi) * ENNReal.ofReal L ^ a ≤
      ∫⁻ θ in Ioc (0 : ℝ) (2 * Real.pi),
        ‖NavierStokesR3.ProblemStatement.navierStokesResidual ν u p t (frame θ x)‖ₑ ^ a := by
  refine (lintegral_circle_ge (fun y ↦ p (t, y) - p₀ (t, y)) x
    (fun θ ↦ (hp θ).sub (hp₀ θ)) L s ha).trans
    (lintegral_mono fun θ ↦ ENNReal.rpow_le_rpow ?_ (zero_le_one.trans ha))
  have h := ofReal_add_le_enorm hs (angular_residual_eq ν u p p₀ t _ (hp θ) (hp₀ θ)) (hL θ)
  rwa [radialEnergy_frame] at h

/-- **From one pressure to every pressure, on a set that is invariant under the rotations.**
For every viscosity `ν`, velocity field `u` and time `t`: let `A` be a measurable set of `ℝ³`
that is invariant under the rotations about the vertical axis, let the space slices at the time
`t` of the pressures `p₀` and `p` be `C¹` at every point of `A`, let `s = ±1`, and let the
angular component of the Navier-Stokes residual of `(u, p₀)`, times `s`, be at least `L` on
`A`. Then for `a ≥ 1` the lower integral over `A` of the `a`-th power of the norm of the
residual of `(u, p)` is at least `(max L 0) ^ a` times the volume of `A`. Nothing is assumed
about `u`, and no measurability of the residuals is assumed. -/
theorem lintegral_residual_ge (ν : ℝ) (u : VelocityField) (p₀ p : PressureField) (t : ℝ)
    {A : Set ℝ^3} {s L a : ℝ} (hA : MeasurableSet A) (hrot : ∀ x ∈ A, ∀ θ : ℝ, frame θ x ∈ A)
    (hp₀ : ∀ x ∈ A, ContDiffAt ℝ 1 (fun y : ℝ^3 ↦ p₀ (t, y)) x)
    (hp : ∀ x ∈ A, ContDiffAt ℝ 1 (fun y : ℝ^3 ↦ p (t, y)) x) (hs : |s| = 1)
    (hL : ∀ x ∈ A, L ≤ s * angular x
      (NavierStokesR3.ProblemStatement.navierStokesResidual ν u p₀ t x)) (ha : 1 ≤ a) :
    ENNReal.ofReal L ^ a * volume A ≤
      ∫⁻ x in A, ‖NavierStokesR3.ProblemStatement.navierStokesResidual ν u p t x‖ₑ ^ a :=
  lintegral_ge_of_angular_ge hA hrot (fun x hx ↦ (hp x hx).sub (hp₀ x hx))
    (fun x hx ↦ angular_residual_eq ν u p p₀ t x (hp x hx) (hp₀ x hx)) hs hL ha

/-! ### Rings around the vertical axis -/

/-- The ring of the points of `ℝ³` with `lo ≤ r² / 2 ≤ hi` and `|z| ≤ w`, where `r` is the
distance from the vertical axis and `z` the height. It is invariant under the rotations about
the vertical axis. -/
def ring (lo hi w : ℝ) : Set ℝ^3 := {x | lo ≤ radialEnergy x ∧ radialEnergy x ≤ hi ∧ |x 2| ≤ w}

/-- A ring is a closed set, so it is measurable. -/
theorem measurableSet_ring (lo hi w : ℝ) : MeasurableSet (ring lo hi w) := by
  have hc : Continuous fun x : ℝ^3 ↦ radialEnergy x := by
    unfold radialEnergy
    fun_prop
  have hz : Continuous fun x : ℝ^3 ↦ |x 2| := by fun_prop
  have h : ring lo hi w = {x : ℝ^3 | lo ≤ radialEnergy x} ∩
      ({x : ℝ^3 | radialEnergy x ≤ hi} ∩ {x : ℝ^3 | |x 2| ≤ w}) := rfl
  rw [h]
  exact ((isClosed_le continuous_const hc).inter
    ((isClosed_le hc continuous_const).inter (isClosed_le hz continuous_const))).measurableSet

/-- A ring is invariant under the rotations about the vertical axis. -/
theorem frame_mem_ring {lo hi w : ℝ} {x : ℝ^3} (hx : x ∈ ring lo hi w) (θ : ℝ) :
    frame θ x ∈ ring lo hi w := by
  obtain ⟨h1, h2, h3⟩ := hx
  refine ⟨?_, ?_, ?_⟩
  · rwa [radialEnergy_frame]
  · rwa [radialEnergy_frame]
  · rwa [frame_two]

/-- The ring with `r² / 2 ≤ κ τ` and `|z| ≤ c₂ τ ^ D` lies in the box with half-widths
`√(2κ) √τ`, `√(2κ) √τ`, `c₂ τ ^ D` around the origin, for `κ ≥ 0`. -/
theorem ring_subset_box {lo κ c₂ D τ : ℝ} (hκ : 0 ≤ κ) :
    ring lo (κ * τ) (c₂ * τ ^ D) ⊆ box (widths (Real.sqrt (2 * κ)) c₂ D τ) := by
  intro x hx
  obtain ⟨-, hhi, hx2⟩ := hx
  have hsq (i : Fin 3) (hi : x i ^ 2 ≤ 2 * radialEnergy x) :
      |x i| ≤ Real.sqrt (2 * κ) * Real.sqrt τ := by
    rw [← Real.sqrt_mul (mul_nonneg zero_le_two hκ)]
    refine Real.abs_le_sqrt ?_
    linarith
  have he : 2 * radialEnergy x = x 0 ^ 2 + x 1 ^ 2 := by
    unfold radialEnergy
    ring
  intro i
  fin_cases i
  · exact hsq 0 (by linarith [sq_nonneg (x 1)])
  · exact hsq 1 (by linarith [sq_nonneg (x 0)])
  · exact hx2

/-- **The rings shrink to the singular point.** For `κ ≥ 0`, `D > 0` and every neighbourhood
`U` of the point `(1, 0)` of space-time, the rings with `r² / 2 ≤ κ (1 - t)` and
`|z| ≤ c₂ (1 - t) ^ D` at the time `t` lie in `U` for `t < 1` close to `1`. -/
theorem exists_ring_subset {κ : ℝ} (hκ : 0 ≤ κ) (c₂ : ℝ) {D : ℝ} (hD : 0 < D)
    {U : Set SpaceTime} (hU : U ∈ 𝓝 ((1 : ℝ), (0 : ℝ^3))) :
    ∃ T : ℝ, T < 1 ∧ ∀ t : ℝ, T < t → t < 1 → ∀ lo : ℝ,
      ∀ x ∈ ring lo (κ * (1 - t)) (c₂ * (1 - t) ^ D), (t, x) ∈ U := by
  obtain ⟨T, hT, hsub⟩ := ForceClass.exists_boxAt_subset (a := 0) le_rfl
    (Real.sqrt (2 * κ)) c₂ hD hU
  refine ⟨T, hT, fun t hTt ht lo x hx ↦ hsub t hTt ht x ?_⟩
  have hz : pack (0 * Real.sqrt (1 - t)) 0 0 = 0 := by simp [pack]
  rw [hz, CriticalNorms.boxAt_zero]
  exact ring_subset_box hκ hx

end NavierStokes.Experiments.Circulation
