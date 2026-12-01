/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
import NavierStokes.Robustness.ResidualLine
import NavierStokes.Robustness.ScalarRigidity
import NavierStokes.Analysis.Calculus.PhysicalCurl
import Questions.NavierStokes

/-!
# A multiple of a flow with a vortex at the singular point: the curl of the force at the origin

## Motivation

Question `perturbation` (Hou's first question; thought experiment `perturb`): can a flow with a
vortex at the singular point be multiplied by a function of time, `c(t) u`, and keep its force,
or keep a force that is smooth at the singular point? The pressure of the multiple is not
known, so the force of the multiple is known only up to a gradient. This module answers with
the vertical component of the curl of the force at the origin, in which no pressure enters:
with the same force the factor is `1` near the singular time, and with a force that is smooth
at the singular point `c - 1` is flat at `t = 1`. The first is for a factor with a nonzero
limit at `t = 1`, the second for a factor that is smooth at `1` with `c(1) ≠ 0`. Both are for
every pressure that is smooth near the origin before the singular time.

## The idea

Let `(u, p)` have the force `f = R (u, p)` (the Navier–Stokes residual, at any viscosity), and
let `c` be a function of time that is differentiable at the time under consideration. Where the
time slice of `u` and the spatial slices of `p` and of a pressure `π` are differentiable, the
flow `c(t) u` with the pressure `π` needs the force

`R (c u, π) = c f + c' u + (c² - c) (u · ∇) u + ∇ (π - c p)`

(`TimeCut.residual_cut` and `ResidualLine.residual_add_pressure`). The pressure is unknown, but
the curl of a gradient vanishes, so the vertical component of the curl at a point is

`curl_z R (c u, π) = c curl_z f + c' curl_z u + (c² - c) curl_z ((u · ∇) u)`,

under all hypotheses of `curlZ_residual_cut`, among them that the spatial slice of `π - c p` is
`C²` at the point. Now let the curl of the flow at the origin blow up like a power of `1 - t`:
suppose that for `t` close to `1`

`curl_z u (t, 0) = 2 α (1 - t)^(-(1 + h))`,
`curl_z ((u · ∇) u) (t, 0) = -2 α κ (1 - t)^(-(2 + h))`,

with `0 < h < 1`, `α ≠ 0` and `κ > 0` (`OriginCurl`), that `u`, `p` and `π` are smooth on a
cylinder `(T, 1) × B(0, ρ)` with `ρ > 0`, and that the residual of `(u, p)` equals there a field
`f` that is smooth on all of space-time. Then, at the origin and at the times `t` of `(T, 1)`
at which the two formulas hold and `c` is differentiable,
`(1 - t)^(2 + h) (curl_z R (c u, π) - c curl_z f) = 2 α ((1 - t) c' - κ (c² - c))`.

If the multiple has the same force `f`, the left side is `(1 - c)` times a term that tends to
zero, because `curl_z f` is bounded near `t = 1`. So in the variable `τ = 1 - t` the factor
solves `τ C' = (C - 1) (-κ C + E)` with `E → 0`. A solution with a nonzero limit has the limit
`1`: otherwise `τ C'` stays away from zero and `C` grows like a logarithm. Then
`(C - 1)² τ^κ` is nonincreasing in `τ` and tends to zero as `τ ↓ 0`, so `C = 1` near `τ = 0`.

If the force of the multiple is only known to agree with a field `g` that is smooth at the
singular point, and `c` is smooth at `1`, the identity reads `Ψ = (1 - t)^(-(2 + h)) Φ` for
`t < 1` close to `1`, with `Ψ = curl_z g - c curl_z f` and `Φ = 2 α ((1 - t) c' - κ (c² - c))`,
both smooth at `1`. The exponent is not an integer. A smooth function that equals a non-integer
power of `|t - 1|` times a smooth function has a flat cofactor, so every derivative of `Φ`
vanishes at `1`. Then one argues by induction on `n`. Once the derivatives of `c - 1` of order
below `n` vanish at `1`, the derivative of order `n` of `(1 - t) c' - κ (c² - c)` there is
`-(n + κ)` times that of `c - 1`; for `n = 0` it is `-κ c(1) (c(1) - 1)`. Since `n + κ ≠ 0` and
`c(1) ≠ 0`, every derivative of `c - 1` vanishes at `1`.

For an axisymmetric flow with swirl and no divergence, `α (1 - t)^(-(1 + h))` is the angular
velocity `Ω` of the vortex at the origin, and `κ / (1 - t) = s - w Ω' / Ω`, where `s` is the axial
strain, `w` the axial velocity and `Ω'` the derivative of the angular velocity along the axis,
all at the origin (`curlZ_advection_axis` with the horizontal dilations `a₀ + a₁ = -s`).

## Main results

All statements are for arbitrary fields with the stated regularity, at every viscosity.

* **definition** `NavierStokesR3.AxisCurl.curlZ`: `curlZ w t x` is the vertical component
  `∂₀ w₁ - ∂₁ w₀` of the curl in space of the field `w` at `(t, x)`; it is the third component of
  `NavierStokes.SpatialCurl.spatialCurl`.
* **definition** `NavierStokesR3.AxisCurl.OriginCurl`: `OriginCurl u h α κ T` states the two
  displayed formulas for `T < t < 1`, with `0 < h < 1`, `α ≠ 0`, `κ > 0` and `T < 1`.
* **general lemma** `NavierStokesR3.AxisCurl.curlZ_pressureGradient`: the vertical curl of the
  gradient of a pressure whose spatial slice is `C²` at the point vanishes.
* **general lemma** `NavierStokesR3.AxisCurl.curlZ_residual_cut`: the displayed identity for the
  curl of `R (c u, π)`, for `c` differentiable at the time and under the differentiability
  hypotheses of its statement, among them that the spatial slice of `π - c p` is `C²` at the point.
* **general lemma** `NavierStokesR3.AxisCurl.spatialDerivative_rescale`,
  `NavierStokesR3.AxisCurl.curlZ_rescale`, `NavierStokesR3.AxisCurl.curlZ_advection_rescale`: for
  all `a`, `b` and every field `w`, the derivative in space of `a w (t, b x)` is `a b` times
  that of `w` at `b x`, its vertical curl is `a b` times that of `w` at `b x`, and the vertical
  curl of its advection term is `a² b²` times that of the advection term of `w` at `b x`.
  `NavierStokesR3.AxisCurl.curlZ_scaledVelocity`,
  `NavierStokesR3.AxisCurl.curlZ_advection_scaledVelocity`: at the origin both curls are
  unchanged by the rescaling (10.22) of the paper to a viscosity `ν > 0`.
* **general lemma** `NavierStokesR3.AxisCurl.spatialDerivative_advection`,
  `NavierStokesR3.AxisCurl.curlZ_advection_congr`, `NavierStokesR3.AxisCurl.curlZ_advection_axis`:
  the derivative in space of `(w · ∇) w`; the vertical curl of `(w · ∇) w` at a point depends on
  the spatial slice of `w` near the point only; and that curl is
  `2 (a₀ + a₁) Ω (0) + 2 w_z Ω' (0)` at a point `x` where the velocity is vertical with value
  `w_z`, the two horizontal columns of the derivative of `w` have the diagonal entries `a₀`, `a₁`
  and no vertical component, and the off-diagonal entries are `Ω (s)` and `-Ω (s)` at the points
  `x + s e₂` of the vertical line.
* **general lemma** `NavierStokesR3.AxisCurl.eq_one_of_ode`: if `τ C' = (C - 1) (-κ C + E)` on
  `(0, τ₀]` with `κ > 0`, `E → 0` and `C → C₀ ≠ 0` as `τ ↓ 0`, then `C = 1` near `0`.
* **general lemma** `NavierStokesR3.AxisCurl.flat_of_bracket`: if `ψ` is smooth at `1`,
  `1 + ψ 1 ≠ 0`, `κ > 0` and every derivative of `(1 - t) ψ' - κ (1 + ψ) ψ` vanishes at `1`, then
  every derivative of `ψ` vanishes at `1`.
* **general lemma** `NavierStokesR3.AxisCurl.OriginCurl.mono`: the two formulas hold from every
  later time on.
* **all** `NavierStokesR3.AxisCurl.curlZ_cut_origin`: the identity at the origin for fields that
  are smooth on `(T, 1) × B(0, ρ)` and a force `f` of `(u, p)` that is smooth on space-time.
* **all** `NavierStokesR3.AxisCurl.eq_one_of_same_force`: for every field `u` with `OriginCurl`,
  with `u`, `p` and a pressure `π` smooth on `(T, 1) × B(0, ρ)`, `ρ > 0`, and the residual of
  `(u, p)` equal there to a field `f` that is smooth on space-time: if the residual of
  `(c u, π)` equals the same `f` on the cylinder, and `c` is differentiable on `(T, 1)` with a
  nonzero limit at `t = 1`, then `c = 1` for `t` close to `1`.
* **all** `NavierStokesR3.AxisCurl.sub_one_flat_of_smooth_force`: in the same setting, if the
  residual of `(c u, π)` agrees on the cylinder with a field that is smooth at the singular point
  `(1, 0)`, and `c` is smooth at `1` with `c 1 ≠ 0`, then every derivative of `c - 1` vanishes
  at `1`.

## Relations

* Used here: `NavierStokesR3.TimeCut.residual_cut` (the residual of `c(t) u`),
  `NavierStokesR3.ResidualLine.residual_add_pressure` (a change of the pressure adds a
  gradient) and `NavierStokes.ScalarRigidity.iteratedDeriv_factor_eq_zero` (the flat cofactor of
  a non-integer power).
* Inside the module: `curlZ_cut_origin` is `curlZ_residual_cut` at the origin for fields that
  are smooth on a cylinder. `eq_one_of_same_force` follows from `curlZ_cut_origin` and
  `eq_one_of_ode`. `sub_one_flat_of_smooth_force` follows from `curlZ_cut_origin`,
  `NavierStokes.ScalarRigidity.iteratedDeriv_factor_eq_zero` and `flat_of_bracket`.
* Used later: the flow that the Lean proof of Theorem 1.1 constructs has `OriginCurl` at every
  viscosity `ν > 0`. Its two curls at the origin are computed in
  `NavierStokes.Robustness.CoreCurl` (`NavierStokes.CoreCurl.originCurl`,
  `NavierStokesR3.CoreIsBase.originCurl`), with `curlZ_advection_axis`, `curlZ_scaledVelocity`
  and `curlZ_advection_scaledVelocity`, and the inequality `κ > 0` is a theorem for it
  (`NavierStokes.AxisSwirl.exponent_pos`). So `NavierStokesR3.breakdown_scalar_curl`, the
  corollary of the two conclusions for that flow, does not assume these two traces. Its
  hypotheses on the factor, the pressure, the cylinder and the residual of the multiple still
  apply.
* `NavierStokesR3.breakdown_scalar_rigid` is a statement of another kind about the same
  multiples: its hypothesis is on the velocity difference `(c - 1) u`, not on the force.
* Modules of `NavierStokes/ForceCurl/`, `NavierStokes/AnalyticForce/` and
  `NavierStokes/SelfSimilar/` use the lemmas `curlZ_pressureGradient`, `pressureGradient_apply`
  and `spatialDerivative_rescale`.

## What stays open

* That a given flow has `OriginCurl`: it is a hypothesis of this file, and no instance is
  formalized here. An explicit one exists (checked by hand, not in Lean): the linear vortex
  `u (t, x) = A (t) x` with `A = [[a, -Ω, 0], [Ω, a, 0], [0, 0, -2 a]]`,
  `a = -(1 + h) / (2 (1 - t))` and `Ω = α (1 - t)^(-(1 + h))`. It has no divergence, and
  `A' + A²` is symmetric because `Ω' + 2 a Ω = 0`, so it solves the equations at every viscosity
  with zero force and a quadratic pressure. Its vertical curl is `2 Ω` and that of its advection
  term is `4 a Ω`: this is `OriginCurl` with `κ = 1 + h`. So the hypotheses of the two
  conclusions are consistent.
* The hypothesis that the factor has a nonzero limit cannot be dropped. For the linear vortex
  and every `K > 0` the factor `c = 1 / (1 + K (1 - t)^(-κ))` satisfies
  `(1 - t) c' = κ (c² - c)`, so `c u` solves the equations with the same (zero) force and a
  suitable pressure, and `c → 0`. A factor that tends to zero or has no limit at `t = 1` is not
  covered by the first conclusion.
* The first conclusion uses only local equations. Its priority is not established here. For a
  multiple of a flow as in Theorem 1.1 that solves the equations on all of space, from rest and
  with bounded energy, `c u = u` follows from the uniqueness of smooth solutions (Lemma 10.5 of
  the paper), with no condition on `κ` or on the limit of `c`. Here the equations are used on
  `(T, 1) × B(0, ρ)` only, and no initial value is used.
* Only multiples `c(t) u` of the velocity are treated. Nothing is proved about other
  perturbations, and nothing about a factor that depends on space.
* The second conclusion says that `c - 1` is flat at `t = 1`, for a factor that is smooth at
  `t = 1` with `c 1 ≠ 0`. It does not say that `c = 1`.
* The role of `κ`. The proof of the first conclusion shows that the limit of `c` is `1` using
  `κ ≠ 0` only; that `c = 1` near the singular time needs `κ > 0`: for `κ < 0` the factor
  `c = 1 / (1 + K (1 - t)^(-κ))` solves `(1 - t) c' = κ (c² - c)`, tends to `1` and is not `1`.
  The proof of the second conclusion uses only that `n + κ ≠ 0` for every natural number `n`;
  for `κ = -m` with a natural number `m ≥ 1` the same factor is smooth at `1` and `c - 1` is not
  flat. Both conclusions are stated for `κ > 0` only.
* The regularity asked is more than the proofs use. The pressure `π` is smooth in `(t, x)` on
  `(T, 1) × B(0, ρ)` and the force `f` of `(u, p)` is smooth on all of space-time; the identity
  `curlZ_residual_cut` needs only that the spatial slice of `π - c p` is `C²` at the point. A
  pressure that is not differentiable in space near the origin is not covered.
* The first conclusion is stated on some interval `(T', 1)`. On all of `(T, 1)` it follows by
  uniqueness for the equation of `c`; that is not stated here.

## Implementation notes

`curlZ` is defined through `NavierStokes.SpatialCurl.spatialCurl`, so that its smoothness in
time is `NavierStokes.SpatialCurl.contDiffAt_spatialCurl` and its dependence on the field near
the point is `Core.SpatialCurl.curl_eq_of_eventuallyEq`. `spatialDerivative_rescale` is the
lemma `NavierStokesR3.ViscosityScaling.rescale_spatialDerivative` of the default library under
the name of this module; the advection term of a rescaled field is
`ViscosityScaling.rescale_advection`. The second conclusion uses
`NavierStokes.ScalarRigidity.iteratedDeriv_factor_eq_zero`: a smooth function that equals a
non-integer power of `|t - 1|` times a smooth function has a flat cofactor; here the power is
`-(2 + h)`, and this is where `0 < h < 1` is used. The lemmas `eq_one_of_ode`,
`flat_of_bracket` and the lemmas on `curlZ` are not specific to this library. No private
declaration is used.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Section 4.1 and Appendix B.1: the profile near the axis, with the axial datum (B.1) and the
  angular datum (B.3); Section 10.3: the uniqueness Lemma 10.5; Section 10.4: the rescaling
  (10.22); Theorem 1.1.
-/

noncomputable section

open Set Filter
open scoped Topology ContDiff

namespace NavierStokesR3

open ProblemStatement
open NavierStokes.ProblemStatement (temporalDerivative spatialDerivative advection
  spatialLaplacian pressureGradient coordinateVector)

namespace AxisCurl

open TimeCut
open NavierStokes.SpatialCurl (spatialCurl)

/-- The vertical component of the spatial curl of a field `w` at `(t, x)`. -/
def curlZ (w : VelocityField) (t : ℝ) (x : Space) : ℝ := spatialCurl w (t, x) 2

/-- The vertical curl is `∂₀ w₁ - ∂₁ w₀`. -/
theorem curlZ_eq (w : VelocityField) (t : ℝ) (x : Space) :
    curlZ w t x = spatialDerivative w t x (coordinateVector 0) 1 -
      spatialDerivative w t x (coordinateVector 1) 0 := by
  simp [curlZ, spatialCurl, Core.SpatialCurl.curl, spatialDerivative, coordinateVector]

/-- The vertical curl depends only on the germ of the spatial slice at the point. -/
theorem curlZ_congr {w₁ w₂ : VelocityField} {t : ℝ} {x : Space}
    (h : (fun y : Space ↦ w₁ (t, y)) =ᶠ[𝓝 x] fun y ↦ w₂ (t, y)) : curlZ w₁ t x = curlZ w₂ t x :=
  congrArg (fun v : Space ↦ v 2) (Core.SpatialCurl.curl_eq_of_eventuallyEq h)

/-- The vertical curl is additive on fields whose spatial slices are differentiable at the point. -/
theorem curlZ_add {w₁ w₂ : VelocityField} {t : ℝ} {x : Space}
    (h₁ : DifferentiableAt ℝ (fun y : Space ↦ w₁ (t, y)) x)
    (h₂ : DifferentiableAt ℝ (fun y : Space ↦ w₂ (t, y)) x) :
    curlZ (fun z ↦ w₁ z + w₂ z) t x = curlZ w₁ t x + curlZ w₂ t x := by
  rw [curlZ_eq, curlZ_eq, curlZ_eq]
  unfold spatialDerivative
  rw [fderiv_fun_add h₁ h₂]
  simp only [add_apply, PiLp.add_apply]
  ring

/-- The vertical curl of a field multiplied by a function of time. -/
theorem curlZ_cut (c : ℝ → ℝ) (w : VelocityField) (t : ℝ) (x : Space) :
    curlZ (cut c w) t x = c t * curlZ w t x := by
  rw [curlZ_eq, curlZ_eq, spatialDerivative_cut]
  simp only [smul_apply, PiLp.smul_apply, smul_eq_mul]
  ring

/-- For a field that is smooth at `(t₀, x)`, the vertical curl at `x` is a smooth function of
time at `t₀`. -/
theorem contDiffAt_curlZ {w : VelocityField} {t₀ : ℝ} {x : Space}
    (hw : ContDiffAt ℝ ∞ w ((t₀, x) : SpaceTime)) : ContDiffAt ℝ ∞ (fun t ↦ curlZ w t x) t₀ := by
  have h1 : ContDiffAt ℝ ∞ (spatialCurl w) ((t₀, x) : SpaceTime) :=
    NavierStokes.SpatialCurl.contDiffAt_spatialCurl hw (by simp)
  have h2 : ContDiffAt ℝ ∞ (fun t : ℝ ↦ spatialCurl w (t, x)) t₀ :=
    ContDiffAt.comp (g := spatialCurl w) (f := fun t : ℝ ↦ ((t, x) : SpaceTime)) t₀ h1
      (contDiffAt_id.prodMk contDiffAt_const)
  exact (ContinuousLinearMap.contDiff
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) 2)).contDiffAt.comp t₀ h2

/-- The `j`-th component of the gradient of a pressure is its `j`-th partial derivative. -/
theorem pressureGradient_apply (q : PressureField) (t : ℝ) (x : Space) (j : Fin 3) :
    pressureGradient q t x j = fderiv ℝ (fun y : Space ↦ q (t, y)) x (coordinateVector j) := by
  have h : pressureGradient q t x j =
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) j) (pressureGradient q t x) := rfl
  rw [h]
  unfold pressureGradient
  rw [map_sum, Finset.sum_eq_single j]
  · simp [coordinateVector]
  · intro i _ hij
    simp [coordinateVector, hij]
  · intro hj
    exact absurd (Finset.mem_univ j) hj

/-- **The curl of a gradient vanishes.** If the spatial slice of a pressure is `C²` at `x`, the
vertical curl of its gradient field vanishes at `x`.

Why it matters: the unknown pressure of a changed flow enters the force through a gradient, so
it does not enter the vertical curl of the force.
Proof idea: the two entries of the vertical curl are mixed second derivatives of the pressure,
which agree by the symmetry of the second derivative of a `C²` function. -/
theorem curlZ_pressureGradient {q : PressureField} {t : ℝ} {x : Space}
    (hq : ContDiffAt ℝ 2 (fun y : Space ↦ q (t, y)) x) :
    curlZ (fun z ↦ pressureGradient q z.1 z.2) t x = 0 := by
  set g : Space → ℝ := fun y ↦ q (t, y) with hg
  have hd : DifferentiableAt ℝ (fderiv ℝ g) x :=
    (hq.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hcomp (j : Fin 3) :
      DifferentiableAt ℝ (fun y : Space ↦ fderiv ℝ g y (coordinateVector j)) x :=
    DifferentiableAt.clm_apply hd (differentiableAt_const (coordinateVector j))
  have hG : DifferentiableAt ℝ (fun y : Space ↦ pressureGradient q t y) x := by
    unfold pressureGradient
    exact DifferentiableAt.fun_sum fun i _ ↦ (hcomp i).smul_const (coordinateVector i)
  have hproj (j : Fin 3) (v : Space) :
      spatialDerivative (fun z ↦ pressureGradient q z.1 z.2) t x v j =
        fderiv ℝ (fderiv ℝ g) x v (coordinateVector j) := by
    have h1 : (fun y : Space ↦ pressureGradient q t y j) =
        fun y ↦ fderiv ℝ g y (coordinateVector j) := funext fun y ↦ pressureGradient_apply q t y j
    have h2 : fderiv ℝ (fun y : Space ↦ pressureGradient q t y j) x v =
        spatialDerivative (fun z ↦ pressureGradient q z.1 z.2) t x v j :=
      PDE.Analysis.fderiv_coordinate hG j v
    rw [← h2, h1, fderiv_clm_apply hd (differentiableAt_const (coordinateVector j))]
    simp
  rw [curlZ_eq, hproj 1 (coordinateVector 0), hproj 0 (coordinateVector 1),
    (hq.isSymmSndFDerivAt (by simp)).eq (coordinateVector 0) (coordinateVector 1)]
  ring

/-- **The vertical curl of the force of a multiple of a flow, for every pressure `π` with
`π - c p` of class `C²` in space at the point.** Let `c` be a function of time, differentiable at
`t`, and `π` a pressure. If near `x` the time slices of `u` are differentiable at `t` and the
slices of `p` and `π` are differentiable, the slices of the
residual of `(u, p)`, of `u` and of `(u · ∇) u` are differentiable at `x`, and the slice of
`π - c p` is `C²` at `x`, then
`curl_z R (c u, π) = c curl_z R (u, p) + c' curl_z u + (c² - c) curl_z ((u · ∇) u)` at `(t, x)`.
The pressure does not enter.

Why it matters: it is a necessary condition on the factor `c` that holds for every pressure of
the multiple; the two conclusions of this file are drawn from it at the origin.
Proof idea: near `x` the residual of `(c u, π)` is `c R (u, p) + c' u + (c² - c) (u · ∇) u` plus
the gradient of `π - c p` (`TimeCut.residual_cut`, `ResidualLine.residual_add_pressure`). The
vertical curl is additive, commutes with a factor that depends on time only, and vanishes on
the gradient (`curlZ_pressureGradient`). -/
theorem curlZ_residual_cut (ν : ℝ) {c : ℝ → ℝ} {u : VelocityField} {p π : PressureField}
    {t : ℝ} {x : Space} (hc : DifferentiableAt ℝ c t)
    (hut : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (fun s : ℝ ↦ u (s, y)) t)
    (hp : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (fun w : Space ↦ p (t, w)) y)
    (hπ : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (fun w : Space ↦ π (t, w)) y)
    (hR : DifferentiableAt ℝ (fun y : Space ↦ navierStokesResidual ν u p t y) x)
    (hu : DifferentiableAt ℝ (fun y : Space ↦ u (t, y)) x)
    (hN : DifferentiableAt ℝ (fun y : Space ↦ advection u t y) x)
    (hq : ContDiffAt ℝ 2 (fun y : Space ↦ π (t, y) - c t * p (t, y)) x) :
    curlZ (fun z ↦ navierStokesResidual ν (cut c u) π z.1 z.2) t x =
      c t * curlZ (fun z ↦ navierStokesResidual ν u p z.1 z.2) t x + deriv c t * curlZ u t x +
        (c t ^ 2 - c t) * curlZ (fun z ↦ advection u z.1 z.2) t x := by
  -- the four fields whose sum is the residual near `x`
  let R : VelocityField := fun z ↦ navierStokesResidual ν u p z.1 z.2
  let N : VelocityField := fun z ↦ advection u z.1 z.2
  let q : PressureField := π - cut c p
  let G : VelocityField := fun z ↦ pressureGradient q z.1 z.2
  have hgerm : (fun y : Space ↦ navierStokesResidual ν (cut c u) π t y) =ᶠ[𝓝 x]
      fun y ↦ (cut c R (t, y) + cut (deriv c) u (t, y) +
        cut (fun s ↦ c s ^ 2 - c s) N (t, y)) + G (t, y) := by
    filter_upwards [hut, hp, hπ] with y hy hpy hπy
    have hcp : DifferentiableAt ℝ (fun w : Space ↦ cut c p (t, w)) y := by
      change DifferentiableAt ℝ (fun w : Space ↦ c t • p (t, w)) y
      exact hpy.const_smul (c t)
    have hqd : DifferentiableAt ℝ (fun w : Space ↦ q (t, w)) y := hπy.sub hcp
    have hsum : cut c p + q = π := add_sub_cancel _ _
    have h1 := ResidualLine.residual_add_pressure ν (cut c u) hcp hqd
    rw [hsum] at h1
    rw [h1, residual_cut ν p hc hy]
    rfl
  have hRd : DifferentiableAt ℝ (fun y : Space ↦ cut c R (t, y)) x := by
    change DifferentiableAt ℝ (fun y : Space ↦ c t • navierStokesResidual ν u p t y) x
    exact hR.const_smul (c t)
  have hud : DifferentiableAt ℝ (fun y : Space ↦ cut (deriv c) u (t, y)) x := by
    change DifferentiableAt ℝ (fun y : Space ↦ deriv c t • u (t, y)) x
    exact hu.const_smul (deriv c t)
  have hNd : DifferentiableAt ℝ (fun y : Space ↦ cut (fun s ↦ c s ^ 2 - c s) N (t, y)) x := by
    change DifferentiableAt ℝ (fun y : Space ↦ (c t ^ 2 - c t) • advection u t y) x
    exact hN.const_smul (c t ^ 2 - c t)
  have hq2 : ContDiffAt ℝ 2 (fun y : Space ↦ q (t, y)) x := by
    change ContDiffAt ℝ 2 (fun y : Space ↦ π (t, y) - c t • p (t, y)) x
    simpa only [smul_eq_mul] using hq
  have hGd : DifferentiableAt ℝ (fun y : Space ↦ G (t, y)) x := by
    have hd : DifferentiableAt ℝ (fderiv ℝ (fun y : Space ↦ q (t, y))) x :=
      (hq2.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
    change DifferentiableAt ℝ (fun y : Space ↦ pressureGradient q t y) x
    unfold pressureGradient
    exact DifferentiableAt.fun_sum fun i _ ↦
      (DifferentiableAt.clm_apply hd (differentiableAt_const (coordinateVector i))).smul_const
        (coordinateVector i)
  have h1 : curlZ (fun z ↦ navierStokesResidual ν (cut c u) π z.1 z.2) t x =
      curlZ (fun z ↦ (cut c R z + cut (deriv c) u z + cut (fun s ↦ c s ^ 2 - c s) N z) + G z)
        t x := curlZ_congr hgerm
  rw [h1, curlZ_add ((hRd.add hud).add hNd) hGd, curlZ_add (hRd.add hud) hNd,
    curlZ_add hRd hud, curlZ_cut, curlZ_cut, curlZ_cut, curlZ_pressureGradient hq2, add_zero]

/-! ## The rescaling of a field in space -/

section Rescaling

open ViscosityScaling

/-- **The derivative in space of a rescaled field.** For all `a`, `b` and every field `w`, the
derivative in space of `(t, x) ↦ a w (t, b x)` at `(t, x)` is `a b` times the derivative of `w`
at `(t, b x)`. No differentiability is asked.

Why it matters: the rescaling (10.22) to a viscosity `ν` is of this form, so the gradient of a
rescaled flow is read off the gradient of the flow at viscosity one.
Proof idea: it is `ViscosityScaling.rescale_spatialDerivative`: the chain rule for the
composition with the dilation `x ↦ b x`, in the form that holds for every function. -/
theorem spatialDerivative_rescale (a b : ℝ) (w : VelocityField) (t : ℝ) (x : Space) :
    spatialDerivative (rescale a b w) t x = (a * b) • spatialDerivative w t (b • x) :=
  rescale_spatialDerivative a b w t x

/-- **The vertical curl of a rescaled field.** For all `a`, `b` and every field `w`, the vertical
curl of `(t, x) ↦ a w (t, b x)` at `(t, x)` is `a b` times the vertical curl of `w` at
`(t, b x)`.

Why it matters: it gives the vertical curl of a rescaled flow (`curlZ_scaledVelocity`).
Proof idea: the vertical curl is a difference of two entries of the derivative in space
(`curlZ_eq`); apply `spatialDerivative_rescale`. -/
theorem curlZ_rescale (a b : ℝ) (w : VelocityField) (t : ℝ) (x : Space) :
    curlZ (rescale a b w) t x = a * b * curlZ w t (b • x) := by
  rw [curlZ_eq, curlZ_eq, spatialDerivative_rescale]
  simp only [smul_apply, PiLp.smul_apply, smul_eq_mul]
  ring

/-- **The vertical curl of the advection term of a rescaled field.** For all `a`, `b` and every
field `w`, the vertical curl of the advection term of `(t, x) ↦ a w (t, b x)` at `(t, x)` is
`a² b²` times the vertical curl of the advection term of `w` at `(t, b x)`.

Why it matters: it gives the vertical curl of the advection term of a rescaled flow
(`curlZ_advection_scaledVelocity`).
Proof idea: the advection term of the rescaled field is the advection term of `w`, rescaled
with the amplitude `a² b` (`ViscosityScaling.rescale_advection`); then `curlZ_rescale`. -/
theorem curlZ_advection_rescale (a b : ℝ) (w : VelocityField) (t : ℝ) (x : Space) :
    curlZ (fun z ↦ advection (rescale a b w) z.1 z.2) t x =
      a ^ 2 * b ^ 2 * curlZ (fun z ↦ advection w z.1 z.2) t (b • x) := by
  have hfun : (fun z : SpaceTime ↦ advection (rescale a b w) z.1 z.2) =
      rescale (a ^ 2 * b) b (fun z ↦ advection w z.1 z.2) := by
    funext z
    rw [rescale_advection]
    rfl
  rw [hfun, curlZ_rescale]
  ring

/-- **The rescaling (10.22) keeps the vertical curl at the origin.** For `ν > 0` and every field
`w`, the vertical curl of `scaledVelocity ν w` at `(t, 0)` is that of `w`.

Why it matters: the first formula of `OriginCurl` passes from a flow at viscosity one to its
rescaling at every viscosity `ν > 0`, with the same `α`.
Proof idea: `curlZ_rescale` with `a = √ν` and `b = 1 / √ν`, so `a b = 1`, at the fixed point
`x = 0` of the dilation. -/
theorem curlZ_scaledVelocity {ν : ℝ} (hν : 0 < ν) (w : VelocityField) (t : ℝ) :
    curlZ (scaledVelocity ν w) t 0 = curlZ w t 0 := by
  have hs : Real.sqrt ν ≠ 0 := (Real.sqrt_pos.2 hν).ne'
  rw [scaledVelocity, curlZ_rescale, smul_zero, mul_inv_cancel₀ hs, one_mul]

/-- **The rescaling (10.22) keeps the vertical curl of the advection term at the origin.** For
`ν > 0` and every field `w`, the vertical curl of the advection term of `scaledVelocity ν w` at
`(t, 0)` is that of the advection term of `w`.

Why it matters: the second formula of `OriginCurl` passes to every viscosity `ν > 0`, with the
same `κ`.
Proof idea: `curlZ_advection_rescale` with `a = √ν` and `b = 1 / √ν`, so `a² b² = 1`, at
`x = 0`. -/
theorem curlZ_advection_scaledVelocity {ν : ℝ} (hν : 0 < ν) (w : VelocityField) (t : ℝ) :
    curlZ (fun z ↦ advection (scaledVelocity ν w) z.1 z.2) t 0 =
      curlZ (fun z ↦ advection w z.1 z.2) t 0 := by
  have hs : Real.sqrt ν ≠ 0 := (Real.sqrt_pos.2 hν).ne'
  have h := curlZ_advection_rescale (Real.sqrt ν) (Real.sqrt ν)⁻¹ w t 0
  have h1 : Real.sqrt ν ^ 2 * (Real.sqrt ν)⁻¹ ^ 2 = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ hs, one_pow]
  rw [smul_zero, h1, one_mul] at h
  exact h

end Rescaling

/-! ## The curl of the advection term at a point of the axis -/

/-- **The derivative in space of the advection term.** At a point where the spatial slice of `w`
is `C²`, `D ((w · ∇) w) v = D² w (v, w) + D w (D w v)`.

Why it matters: the curl of the advection term is computed from this formula
(`curlZ_advection_axis`).
Proof idea: the advection term is `D w (y) (w (y))`; differentiate the application of the
derivative to the velocity by the product rule. -/
theorem spatialDerivative_advection {w : VelocityField} {t : ℝ} {x : Space}
    (hw : ContDiffAt ℝ 2 (fun y : Space ↦ w (t, y)) x) (v : Space) :
    spatialDerivative (fun z ↦ advection w z.1 z.2) t x v =
      fderiv ℝ (fun y : Space ↦ spatialDerivative w t y) x v (w (t, x)) +
        spatialDerivative w t x (spatialDerivative w t x v) := by
  have hd1 : DifferentiableAt ℝ (fun y : Space ↦ w (t, y)) x := hw.differentiableAt (by norm_num)
  have hd2 : DifferentiableAt ℝ (fderiv ℝ (fun y : Space ↦ w (t, y))) x :=
    (hw.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have h := (hd2.hasFDerivAt.clm_apply hd1.hasFDerivAt).fderiv
  change fderiv ℝ (fun y : Space ↦ fderiv ℝ (fun y' : Space ↦ w (t, y')) y (w (t, y))) x v = _
  rw [h]
  simp only [add_apply, ContinuousLinearMap.coe_comp, Function.comp_apply,
    ContinuousLinearMap.flip_apply]
  rw [add_comm]
  rfl

/-- **The vertical curl of the advection term depends on the germ of the field only.** If the
spatial slices of `w₁` and `w₂` at time `t` agree near `x`, the vertical curls of their advection
terms at `(t, x)` agree.

Why it matters: a flow that equals the base flow near the origin has the curl of the advection
term of the base flow there (`NavierStokesR3.CoreIsBase.originCurl`).
Proof idea: where the two slices agree near a point, their derivatives and their values agree
at the point, so the two advection terms agree near `x`; then `curlZ_congr`. -/
theorem curlZ_advection_congr {w₁ w₂ : VelocityField} {t : ℝ} {x : Space}
    (h : (fun y : Space ↦ w₁ (t, y)) =ᶠ[𝓝 x] fun y ↦ w₂ (t, y)) :
    curlZ (fun z ↦ advection w₁ z.1 z.2) t x = curlZ (fun z ↦ advection w₂ z.1 z.2) t x := by
  apply curlZ_congr
  filter_upwards [h.eventuallyEq_nhds] with y hy
  have hv : w₁ (t, y) = w₂ (t, y) := hy.eq_of_nhds
  change spatialDerivative w₁ t y (w₁ (t, y)) = spatialDerivative w₂ t y (w₂ (t, y))
  unfold spatialDerivative
  rw [hy.fderiv_eq, hv]

/-- **The vertical curl of the advection term on the axis of a swirling flow.** Let the spatial
slice of `w` be `C²` at `x`. Suppose that at `x` the velocity is vertical, `w = w_z e₂`, and that
the two horizontal columns of its derivative have the diagonal entries `∂₀ w₀ = a₀`,
`∂₁ w₁ = a₁` and no vertical component, `∂₀ w₂ = ∂₁ w₂ = 0`. Suppose that along the vertical
line through `x` the two off-diagonal derivatives are `∂₀ w₁ = Ω s` and `∂₁ w₀ = -Ω s` at
`x + s e₂`, for `s` near `0`, with `Ω` differentiable at `0` with derivative `Ω'`. Then the
vertical curl of `(w · ∇) w` at `x` is `2 (a₀ + a₁) Ω 0 + 2 w_z Ω'`. For a field without
divergence `a₀ + a₁` is minus the vertical strain `∂₂ w₂`.

Why it matters: on the axis of a swirling flow the curl of the advection term is given by the
angular velocity, its derivative along the axis, the axial velocity and the horizontal
dilations. For the base flow this is the second formula of `OriginCurl`
(`NavierStokes.CoreCurl.curlZ_advection`).
Proof idea: by `spatialDerivative_advection` the two entries are
`D² w (e_i, w) + D w (D w e_i)`. The velocity is vertical, so the first term is `w_z` times the
derivative of an off-diagonal entry along the axis, which is `±Ω'` by the symmetry of the second
derivative. The second term is read off the two horizontal columns. -/
theorem curlZ_advection_axis {w : VelocityField} {t : ℝ} {x : Space} {a₀ a₁ wz Ω' : ℝ}
    {Ω : ℝ → ℝ} (hw : ContDiffAt ℝ 2 (fun y : Space ↦ w (t, y)) x)
    (hval : w (t, x) = wz • coordinateVector 2)
    (h00 : spatialDerivative w t x (coordinateVector 0) 0 = a₀)
    (h11 : spatialDerivative w t x (coordinateVector 1) 1 = a₁)
    (h02 : spatialDerivative w t x (coordinateVector 0) 2 = 0)
    (h12 : spatialDerivative w t x (coordinateVector 1) 2 = 0)
    (hΩ0 : ∀ᶠ s in 𝓝 (0 : ℝ),
      spatialDerivative w t (x + s • coordinateVector 2) (coordinateVector 0) 1 = Ω s)
    (hΩ1 : ∀ᶠ s in 𝓝 (0 : ℝ),
      spatialDerivative w t (x + s • coordinateVector 2) (coordinateVector 1) 0 = -Ω s)
    (hΩ : HasDerivAt Ω Ω' 0) :
    curlZ (fun z ↦ advection w z.1 z.2) t x = 2 * (a₀ + a₁) * Ω 0 + 2 * wz * Ω' := by
  have hd2 : DifferentiableAt ℝ (fderiv ℝ (fun y : Space ↦ w (t, y))) x :=
    (hw.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  -- the off-diagonal entries at `x` itself
  have h01 : spatialDerivative w t x (coordinateVector 0) 1 = Ω 0 := by
    simpa using hΩ0.self_of_nhds
  have h10 : spatialDerivative w t x (coordinateVector 1) 0 = -Ω 0 := by
    simpa using hΩ1.self_of_nhds
  -- the second derivative in the vertical direction is the derivative along the vertical line
  have hline : HasDerivAt (fun s : ℝ ↦ x + s • coordinateVector 2) (coordinateVector 2) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (coordinateVector 2)).const_add x
  have hpath : HasDerivAt (fun s : ℝ ↦ spatialDerivative w t (x + s • coordinateVector 2))
      (fderiv ℝ (fun y : Space ↦ spatialDerivative w t y) x (coordinateVector 2)) 0 :=
    HasFDerivAt.comp_hasDerivAt_of_eq (x := (0 : ℝ)) hd2.hasFDerivAt hline (by simp)
  have hcomp (v : Space) (i : Fin 3) :
      HasDerivAt (fun s : ℝ ↦ spatialDerivative w t (x + s • coordinateVector 2) v i)
        (fderiv ℝ (fun y : Space ↦ spatialDerivative w t y) x (coordinateVector 2) v i) 0 := by
    have h1 := hpath.clm_apply (hasDerivAt_const (0 : ℝ) v)
    simp only [map_zero, add_zero] at h1
    exact (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) i).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h1
  have hsymm (v : Space) :
      fderiv ℝ (fun y : Space ↦ spatialDerivative w t y) x v (coordinateVector 2) =
        fderiv ℝ (fun y : Space ↦ spatialDerivative w t y) x (coordinateVector 2) v :=
    (hw.isSymmSndFDerivAt (by simp)).eq v (coordinateVector 2)
  have hs0 : fderiv ℝ (fun y : Space ↦ spatialDerivative w t y) x (coordinateVector 2)
      (coordinateVector 0) 1 = Ω' :=
    (hcomp (coordinateVector 0) 1).unique (hΩ.congr_of_eventuallyEq hΩ0)
  have hs1 : fderiv ℝ (fun y : Space ↦ spatialDerivative w t y) x (coordinateVector 2)
      (coordinateVector 1) 0 = -Ω' :=
    (hcomp (coordinateVector 1) 0).unique (hΩ.neg.congr_of_eventuallyEq hΩ1)
  -- the two horizontal columns of the derivative
  have hv0 : spatialDerivative w t x (coordinateVector 0) =
      a₀ • coordinateVector 0 + Ω 0 • coordinateVector 1 := by
    ext i
    fin_cases i
    · simpa [coordinateVector] using h00
    · simpa [coordinateVector] using h01
    · simpa [coordinateVector] using h02
  have hv1 : spatialDerivative w t x (coordinateVector 1) =
      (-Ω 0) • coordinateVector 0 + a₁ • coordinateVector 1 := by
    ext i
    fin_cases i
    · simpa [coordinateVector] using h10
    · simpa [coordinateVector] using h11
    · simpa [coordinateVector] using h12
  have hA0 : spatialDerivative (fun z ↦ advection w z.1 z.2) t x (coordinateVector 0) 1 =
      wz * Ω' + (a₀ + a₁) * Ω 0 := by
    rw [spatialDerivative_advection hw, hval, map_smul, hsymm, hv0, map_add, map_smul, map_smul]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hs0, h01, h11]
    ring
  have hA1 : spatialDerivative (fun z ↦ advection w z.1 z.2) t x (coordinateVector 1) 0 =
      -(wz * Ω') - (a₀ + a₁) * Ω 0 := by
    rw [spatialDerivative_advection hw, hval, map_smul, hsymm, hv1, map_add, map_smul, map_smul]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hs1, h00, h10]
    ring
  rw [curlZ_eq, hA0, hA1]
  ring

/-! ## The amplitude equation of a multiple with the same force -/

/-- If `τ C'(τ)` stays away from zero with one sign on `(0, τ₁]`, then `C` is unbounded there:
`m (log τ₁ - log τ) ≤ C τ₁ - C τ` for `m ≤ τ C'`, `m > 0`. -/
theorem log_le_sub {C C' : ℝ → ℝ} {τ₁ m : ℝ}
    (hC : ∀ τ ∈ Ioc 0 τ₁, HasDerivAt C (C' τ) τ) (hm : ∀ τ ∈ Ioc 0 τ₁, m ≤ τ * C' τ)
    {τ : ℝ} (hτ : τ ∈ Ioc 0 τ₁) : m * (Real.log τ₁ - Real.log τ) ≤ C τ₁ - C τ := by
  -- `g s = C s - m log s` is monotone on `[τ, τ₁]`
  have hmono : MonotoneOn (fun s ↦ C s - m * Real.log s) (Icc τ τ₁) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc τ τ₁)
      (f' := fun s ↦ C' s - m * s⁻¹)
    · intro s hs
      have hs0 : 0 < s := hτ.1.trans_le hs.1
      exact ((hC s ⟨hs0, hs.2⟩).continuousAt.sub
        (continuousAt_const.mul (Real.continuousAt_log hs0.ne'))).continuousWithinAt
    · intro s hs
      rw [interior_Icc] at hs
      have hs0 : 0 < s := hτ.1.trans hs.1
      exact ((hC s ⟨hs0, hs.2.le⟩).sub ((Real.hasDerivAt_log hs0.ne').const_mul m)).hasDerivWithinAt
    · intro s hs
      rw [interior_Icc] at hs
      have hs0 : 0 < s := hτ.1.trans hs.1
      have h := hm s ⟨hs0, hs.2.le⟩
      have : m * s⁻¹ ≤ C' s := by
        rw [← div_eq_mul_inv, div_le_iff₀ hs0]
        linarith
      linarith
  have h := hmono ⟨le_rfl, hτ.2⟩ ⟨hτ.2, le_rfl⟩ hτ.2
  simp only at h
  linarith

/-- **The amplitude equation: a solution with a nonzero limit is one near zero.** Let `C` be
differentiable on `(0, τ₀]` with `τ C'(τ) = (C τ - 1) (-κ C τ + E τ)`, where `κ > 0` and
`E τ → 0` as `τ ↓ 0`, and let `C τ → C₀ ≠ 0`. Then `C = 1` on some `(0, τ₁]`.

Why it matters: this is the equation of the factor of a multiple with the same force, written
in the variable `τ = 1 - t`; its only solution with a nonzero limit at the singular time
is `1`.
Proof idea: if `C₀ ≠ 1`, then `τ C'` has a nonzero limit, so `C` changes by at least a multiple
of `log (τ₁ / τ)` (`log_le_sub`) and cannot have a limit. So `C₀ = 1`. Then
`(C - 1)² τ^κ` is nonincreasing in `τ` near `0` and tends to `0` as `τ ↓ 0`, hence it is
zero. -/
theorem eq_one_of_ode {C C' E : ℝ → ℝ} {κ τ₀ C₀ : ℝ} (hκ : 0 < κ) (hτ₀ : 0 < τ₀)
    (hC : ∀ τ ∈ Ioc 0 τ₀, HasDerivAt C (C' τ) τ)
    (hode : ∀ τ ∈ Ioc 0 τ₀, τ * C' τ = (C τ - 1) * (-κ * C τ + E τ))
    (hE : Tendsto E (𝓝[>] 0) (𝓝 0)) (hlim : Tendsto C (𝓝[>] 0) (𝓝 C₀)) (hC₀ : C₀ ≠ 0) :
    ∃ τ₁ ∈ Ioc 0 τ₀, ∀ τ ∈ Ioc 0 τ₁, C τ = 1 := by
  -- Step 1: the limit is one.
  have hone : C₀ = 1 := by
    by_contra hne
    set m₀ : ℝ := (C₀ - 1) * (-κ * C₀) with hm₀
    have hm₀ne : m₀ ≠ 0 := mul_ne_zero (sub_ne_zero.2 hne) (mul_ne_zero (neg_ne_zero.2 hκ.ne') hC₀)
    have hprod : Tendsto (fun τ ↦ (C τ - 1) * (-κ * C τ + E τ)) (𝓝[>] 0) (𝓝 m₀) := by
      have h1 : Tendsto (fun τ ↦ C τ - 1) (𝓝[>] 0) (𝓝 (C₀ - 1)) := hlim.sub_const 1
      have h2 : Tendsto (fun τ ↦ -κ * C τ + E τ) (𝓝[>] 0) (𝓝 (-κ * C₀ + 0)) :=
        (hlim.const_mul (-κ)).add hE
      simpa [hm₀] using h1.mul h2
    -- work with the sign of `m₀`
    obtain ⟨σ, hpos⟩ : ∃ σ : ℝ, 0 < σ * m₀ := by
      rcases lt_or_gt_of_ne hm₀ne with h | h
      · exact ⟨-1, by linarith⟩
      · exact ⟨1, by linarith⟩
    have hev : ∀ᶠ τ in 𝓝[>] (0 : ℝ), σ * m₀ / 2 ≤ σ * ((C τ - 1) * (-κ * C τ + E τ)) := by
      have h := (hprod.const_mul σ).eventually (eventually_ge_nhds (half_lt_self hpos))
      exact h
    have hIoc : ∀ᶠ τ in 𝓝[>] (0 : ℝ), τ ∈ Ioc 0 τ₀ :=
      Ioc_mem_nhdsGT hτ₀
    obtain ⟨τ₁, hτ₁pos, hτ₁⟩ : ∃ τ₁ : ℝ, 0 < τ₁ ∧ ∀ τ ∈ Ioc 0 τ₁,
        τ ∈ Ioc 0 τ₀ ∧ σ * m₀ / 2 ≤ σ * ((C τ - 1) * (-κ * C τ + E τ)) := by
      have h := hIoc.and hev
      rw [(nhdsGT_basis (0 : ℝ)).eventually_iff] at h
      obtain ⟨τ₂, hτ₂, hsub⟩ := h
      refine ⟨τ₂ / 2, by positivity, fun τ hτ ↦ hsub ⟨hτ.1, by linarith [hτ.2]⟩⟩
    have hbound (τ : ℝ) (hτ : τ ∈ Ioc 0 τ₁) :
        σ * m₀ / 2 * (Real.log τ₁ - Real.log τ) ≤ σ * C τ₁ - σ * C τ := by
      refine log_le_sub (C := fun s ↦ σ * C s) (C' := fun s ↦ σ * C' s)
        (fun s hs ↦ ((hC s (hτ₁ s hs).1).const_mul σ)) (fun s hs ↦ ?_) hτ
      have h := (hτ₁ s hs).2
      rw [← hode s (hτ₁ s hs).1] at h
      have he : s * (σ * C' s) = σ * (s * C' s) := by ring
      rw [he]
      exact h
    -- the right side is bounded, the left is not
    have hbdd : ∃ K : ℝ, ∀ᶠ τ in 𝓝[>] (0 : ℝ), σ * C τ₁ - σ * C τ ≤ K := by
      have h : Tendsto (fun τ ↦ σ * C τ₁ - σ * C τ) (𝓝[>] 0) (𝓝 (σ * C τ₁ - σ * C₀)) :=
        tendsto_const_nhds.sub (hlim.const_mul σ)
      exact ⟨σ * C τ₁ - σ * C₀ + 1, h.eventually (eventually_le_nhds (by linarith))⟩
    obtain ⟨K, hK⟩ := hbdd
    have hlog : Tendsto (fun τ ↦ σ * m₀ / 2 * (Real.log τ₁ - Real.log τ)) (𝓝[>] 0) atTop := by
      have h0 : Tendsto (fun τ ↦ -Real.log τ) (𝓝[>] 0) atTop :=
        tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
      have h1 : Tendsto (fun τ ↦ Real.log τ₁ - Real.log τ) (𝓝[>] 0) atTop := by
        have h := tendsto_atTop_add_const_left (𝓝[>] (0 : ℝ)) (Real.log τ₁) h0
        simpa [sub_eq_add_neg] using h
      exact h1.const_mul_atTop (by positivity)
    have hev2 : ∀ᶠ τ in 𝓝[>] (0 : ℝ), τ ∈ Ioc 0 τ₁ := Ioc_mem_nhdsGT hτ₁pos
    obtain ⟨τ, hτK, hτlarge, hτmem⟩ :=
      (hK.and ((hlog.eventually (eventually_gt_atTop K)).and hev2)).exists
    linarith [hbound τ hτmem]
  subst hone
  -- Step 2: `y = C - 1` vanishes near zero, because `y² τ^κ` is nonincreasing.
  have hrate : ∀ᶠ τ in 𝓝[>] (0 : ℝ), -κ * C τ + E τ ≤ -κ / 2 := by
    have h : Tendsto (fun τ ↦ -κ * C τ + E τ) (𝓝[>] 0) (𝓝 (-κ * 1 + 0)) :=
      (hlim.const_mul (-κ)).add hE
    exact h.eventually (eventually_le_nhds (by linarith))
  have hIoc : ∀ᶠ τ in 𝓝[>] (0 : ℝ), τ ∈ Ioc 0 τ₀ := Ioc_mem_nhdsGT hτ₀
  obtain ⟨τ₁, hτ₁pos, hτ₁⟩ : ∃ τ₁ : ℝ, 0 < τ₁ ∧ ∀ τ ∈ Ioc 0 τ₁,
      τ ∈ Ioc 0 τ₀ ∧ -κ * C τ + E τ ≤ -κ / 2 := by
    have h := hIoc.and hrate
    rw [(nhdsGT_basis (0 : ℝ)).eventually_iff] at h
    obtain ⟨τ₂, hτ₂, hsub⟩ := h
    exact ⟨τ₂ / 2, by positivity, fun τ hτ ↦ hsub ⟨hτ.1, by linarith [hτ.2]⟩⟩
  refine ⟨τ₁, ⟨hτ₁pos, (hτ₁ τ₁ ⟨hτ₁pos, le_rfl⟩).1.2⟩, fun τ hτ ↦ ?_⟩
  by_contra hne
  have hy : C τ - 1 ≠ 0 := sub_ne_zero.2 hne
  -- `φ s = (C s - 1)² s^κ` is antitone on `(0, τ]`
  let φ : ℝ → ℝ := fun s ↦ (C s - 1) ^ 2 * s ^ κ
  have hφ (s : ℝ) (hs : s ∈ Ioc 0 τ) :
      HasDerivAt φ (2 * (C s - 1) * C' s * s ^ κ + (C s - 1) ^ 2 * (κ * s ^ (κ - 1))) s := by
    have hs₁ : s ∈ Ioc 0 τ₁ := ⟨hs.1, hs.2.trans hτ.2⟩
    have h1 : HasDerivAt (fun s ↦ (C s - 1) ^ 2) (2 * (C s - 1) * C' s) s := by
      simpa using ((hC s (hτ₁ s hs₁).1).sub_const 1).fun_pow 2
    have h2 : HasDerivAt (fun s : ℝ ↦ s ^ κ) (κ * s ^ (κ - 1)) s :=
      Real.hasDerivAt_rpow_const (Or.inl hs.1.ne')
    exact h1.fun_mul h2
  have hanti : ∀ s ∈ Ioc 0 τ, φ τ ≤ φ s := by
    intro s hs
    have hmono : AntitoneOn φ (Icc s τ) := by
      apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc s τ)
        (f' := fun r ↦ 2 * (C r - 1) * C' r * r ^ κ + (C r - 1) ^ 2 * (κ * r ^ (κ - 1)))
      · intro r hr
        exact (hφ r ⟨hs.1.trans_le hr.1, hr.2⟩).continuousAt.continuousWithinAt
      · intro r hr
        rw [interior_Icc] at hr
        exact (hφ r ⟨hs.1.trans hr.1, hr.2.le⟩).hasDerivWithinAt
      · intro r hr
        rw [interior_Icc] at hr
        have hr0 : 0 < r := hs.1.trans hr.1
        have hr₁ : r ∈ Ioc 0 τ₁ := ⟨hr0, hr.2.le.trans hτ.2⟩
        have hode' := hode r (hτ₁ r hr₁).1
        have hrate' := (hτ₁ r hr₁).2
        have hpow : r ^ κ = r * r ^ (κ - 1) := by
          have h := Real.rpow_add hr0 1 (κ - 1)
          rw [Real.rpow_one] at h
          rw [← h]
          congr 1
          ring
        have hpk : 0 ≤ r ^ (κ - 1) := Real.rpow_nonneg hr0.le _
        have hsq : 0 ≤ (C r - 1) ^ 2 := sq_nonneg _
        -- derivative = (C r - 1)² r^(κ-1) (2 (-κ C r + E r) + κ) ≤ 0
        have hd : 2 * (C r - 1) * C' r * r ^ κ + (C r - 1) ^ 2 * (κ * r ^ (κ - 1)) =
            (C r - 1) ^ 2 * r ^ (κ - 1) * (2 * (-κ * C r + E r) + κ) := by
          rw [hpow]
          have : 2 * (C r - 1) * C' r * (r * r ^ (κ - 1)) =
              2 * (C r - 1) * (r * C' r) * r ^ (κ - 1) := by ring
          rw [this, hode']
          ring
        rw [hd]
        exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hsq hpk) (by linarith)
    exact hmono ⟨le_rfl, hs.2⟩ ⟨hs.2, le_rfl⟩ hs.2
  -- but `φ s → 0` as `s ↓ 0`
  have hφ0 : Tendsto φ (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun s ↦ (C s - 1) ^ 2) (𝓝[>] 0) (𝓝 ((1 - 1) ^ 2)) :=
      (hlim.sub_const 1).pow 2
    have h2 : Tendsto (fun s : ℝ ↦ s ^ κ) (𝓝[>] 0) (𝓝 0) := by
      have h := (Real.continuousAt_rpow_const 0 κ (Or.inr hκ.le)).tendsto
      rw [Real.zero_rpow hκ.ne'] at h
      exact h.mono_left nhdsWithin_le_nhds
    simpa [φ] using h1.mul h2
  have hφτ : 0 < φ τ := mul_pos (sq_pos_of_ne_zero hy) (Real.rpow_pos_of_pos hτ.1 κ)
  have hev : ∀ᶠ s in 𝓝[>] (0 : ℝ), φ s < φ τ := hφ0.eventually (eventually_lt_nhds hφτ)
  have hev2 : ∀ᶠ s in 𝓝[>] (0 : ℝ), s ∈ Ioc 0 τ := Ioc_mem_nhdsGT hτ.1
  obtain ⟨s, hs1, hs2⟩ := (hev.and hev2).exists
  linarith [hanti s hs2]

/-! ## The bracket `(1 - t) ψ' - κ (1 + ψ) ψ` -/

/-- The iterated derivatives of `t ↦ 1 - t` at `1`: `-1` for the first, zero otherwise. -/
theorem iteratedDeriv_one_sub (i : ℕ) :
    iteratedDeriv i (fun t : ℝ ↦ 1 - t) 1 = if i = 1 then -1 else 0 := by
  rcases i with _ | i
  · simp [iteratedDeriv_zero]
  · rw [iteratedDeriv_succ']
    have hd : deriv (fun t : ℝ ↦ 1 - t) = fun _ ↦ (-1 : ℝ) := by
      funext t
      exact ((hasDerivAt_id t).const_sub 1).deriv
    rw [hd, iteratedDeriv_const]
    rcases i with _ | i <;> simp

/-- **A flat bracket forces a flat amplitude error.** Let `ψ` be smooth at `1` with
`1 + ψ 1 ≠ 0`, let `κ > 0`, and suppose that every derivative of
`t ↦ (1 - t) ψ'(t) - κ (1 + ψ t) ψ t` vanishes at `1`. Then every derivative of `ψ` vanishes
at `1`. The proof compares the derivatives of order `n` by the Leibniz rule: the bracket
contributes `-(n + κ) ψ⁽ⁿ⁾(1)` once the lower derivatives of `ψ` vanish.

Why it matters: with `ψ = c - 1` the bracket is the expression `(1 - t) c' - κ (c² - c)` that
the curl identity at the origin controls; its flatness gives the flatness of `c - 1`. -/
theorem flat_of_bracket {ψ : ℝ → ℝ} {κ : ℝ} (hκ : 0 < κ) (hψ : ContDiffAt ℝ ∞ ψ 1)
    (h1 : 1 + ψ 1 ≠ 0)
    (hB : ∀ n : ℕ,
      iteratedDeriv n (fun t ↦ (1 - t) * deriv ψ t - κ * ((1 + ψ t) * ψ t)) 1 = 0) (n : ℕ) :
    iteratedDeriv n ψ 1 = 0 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have hψn : ContDiffAt ℝ n ψ 1 := hψ.of_le (mod_cast le_top)
    have hdψ : ContDiffAt ℝ ∞ (deriv ψ) 1 := hψ.derivWithin (m := ∞) (by simp)
    have hdψn : ContDiffAt ℝ n (deriv ψ) 1 := hdψ.of_le (mod_cast le_top)
    have hlin : ContDiffAt ℝ n (fun t : ℝ ↦ 1 - t) 1 := contDiffAt_const.sub contDiffAt_id
    have h1ψ : ContDiffAt ℝ n (fun t ↦ 1 + ψ t) 1 := contDiffAt_const.add hψn
    -- The term `(1 - t) ψ'`: its derivative of order `n` at `1` is `-n ψ⁽ⁿ⁾(1)`.
    have hP1 : iteratedDeriv n (fun t ↦ (1 - t) * deriv ψ t) 1 =
        -(n : ℝ) * iteratedDeriv n ψ 1 := by
      rw [iteratedDeriv_fun_mul hlin hdψn]
      rcases n with _ | n
      · simp [iteratedDeriv_one_sub]
      · rw [Finset.sum_eq_single 1]
        · rw [iteratedDeriv_one_sub, Nat.choose_one_right, Nat.add_sub_cancel,
            iteratedDeriv_succ']
          push_cast
          ring
        · intro i _ hi
          rw [iteratedDeriv_one_sub]
          simp only [hi, ↓reduceIte]
          ring
        · intro hmem
          exact absurd (Finset.mem_range.2 (by omega)) hmem
    -- The term `(1 + ψ) ψ`: the lower derivatives of `ψ` vanish by induction, one term remains.
    have hP2 : iteratedDeriv n (fun t ↦ (1 + ψ t) * ψ t) 1 =
        (1 + ψ 1) * iteratedDeriv n ψ 1 := by
      rw [iteratedDeriv_fun_mul h1ψ hψn, Finset.sum_eq_single 0]
      · simp [iteratedDeriv_zero]
      · intro i hi hi0
        have hlt : n - i < n := by
          have := Finset.mem_range.1 hi
          omega
        rw [ih (n - i) hlt, mul_zero]
      · intro hmem
        exact absurd (Finset.mem_range.2 (Nat.succ_pos n)) hmem
    -- The derivative of order `n` of the bracket vanishes: `ψ 1 = 0` for `n = 0`, and
    -- `(n + κ) ψ⁽ⁿ⁾(1) = 0` for `n > 0`.
    have hsum := hB n
    rw [iteratedDeriv_fun_sub (hlin.mul hdψn) (contDiffAt_const.mul (h1ψ.mul hψn)), hP1,
      iteratedDeriv_const_mul_field, hP2] at hsum
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp only [iteratedDeriv_zero, Nat.cast_zero, neg_zero, zero_mul, zero_sub, neg_eq_zero,
        mul_eq_zero] at hsum ⊢
      rcases hsum with h | h | h
      · exact absurd h hκ.ne'
      · exact absurd h h1
      · exact h
    · have h0 : ψ 1 = 0 := by simpa [iteratedDeriv_zero] using ih 0 hn
      rw [h0, add_zero, one_mul] at hsum
      have hprod : ((n : ℝ) + κ) * iteratedDeriv n ψ 1 = 0 := by linarith
      exact (mul_eq_zero.1 hprod).resolve_left (by positivity)

/-! ## The curls at the origin, and the two rigidity statements -/

/-- **The curl of a flow and of its advection term at the origin.** For `T < t < 1` the vertical
curl of the velocity at the origin is `2 α (1 - t)^(-(1 + h))` and the vertical curl of
`(u · ∇) u` there is `-2 α κ (1 - t)^(-(2 + h))`, with `0 < h < 1`, `α ≠ 0`, `κ > 0` and
`T < 1`. -/
structure OriginCurl (u : VelocityField) (h α κ T : ℝ) : Prop where
  /-- The exponent is positive. -/
  h_pos : 0 < h
  /-- The exponent is below one. -/
  h_lt : h < 1
  /-- The angular velocity at the origin does not vanish. -/
  alpha_ne : α ≠ 0
  /-- The number `κ` is positive: the curl of the advection term has the sign opposite to the
  curl of the velocity. -/
  kappa_pos : 0 < κ
  /-- The two formulas hold on a time interval that ends at the singular time. -/
  lt_one : T < 1
  /-- The vertical curl of the velocity at the origin. -/
  curl : ∀ t : ℝ, T < t → t < 1 → curlZ u t 0 = 2 * α * (1 - t) ^ (-(1 + h))
  /-- The vertical curl of the advection term at the origin. -/
  curl_advection : ∀ t : ℝ, T < t → t < 1 →
    curlZ (fun z ↦ advection u z.1 z.2) t 0 = -(2 * α * κ) * (1 - t) ^ (-(2 + h))

/-- **The two formulas hold from every later time on.** If `u` has `OriginCurl u h α κ T` and
`T ≤ T' < 1`, then `u` has `OriginCurl u h α κ T'`.

Why it matters: the two conclusions are applied on a cylinder that starts after the time from
which the formulas hold and after the time from which the pressure of the multiple is smooth.
Proof idea: the formulas are stated for all times in `(T, 1)`, and `(T', 1)` is a subset. -/
theorem OriginCurl.mono {u : VelocityField} {h α κ T T' : ℝ} (tr : OriginCurl u h α κ T)
    (hT : T ≤ T') (hT' : T' < 1) : OriginCurl u h α κ T' :=
  { h_pos := tr.h_pos
    h_lt := tr.h_lt
    alpha_ne := tr.alpha_ne
    kappa_pos := tr.kappa_pos
    lt_one := hT'
    curl := fun t ht ht1 ↦ tr.curl t (hT.trans_lt ht) ht1
    curl_advection := fun t ht ht1 ↦ tr.curl_advection t (hT.trans_lt ht) ht1 }

section Rigidity

variable {ν : ℝ} {u f : VelocityField} {p π : PressureField} {c : ℝ → ℝ} {h α κ T ρ : ℝ}

/-- The slices of a field that is smooth on an open set of space-time are smooth. -/
private theorem slice_contDiffAt {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {w : SpaceTime → V} {s : Set SpaceTime} (hs : IsOpen s) (hw : ContDiffOn ℝ ∞ w s) {t : ℝ}
    {y : Space} (hz : ((t, y) : SpaceTime) ∈ s) :
    ContDiffAt ℝ ∞ (fun x : Space ↦ w (t, x)) y ∧ ContDiffAt ℝ ∞ (fun r : ℝ ↦ w (r, y)) t := by
  have hat := hw.contDiffAt (hs.mem_nhds hz)
  exact ⟨ContDiffAt.comp y hat (contDiffAt_const.prodMk contDiffAt_id),
    ContDiffAt.comp t hat (contDiffAt_id.prodMk contDiffAt_const)⟩

/-- **The curl identity at the origin.** Let `ρ > 0`, let `u`, `p` and `π` be smooth on
`(T, 1) × B(0, ρ)`, and let the residual of `(u, p)` equal there a field `f` that is smooth on
all of space-time. For `T < t < 1` and `c` differentiable at `t`, the vertical curl at the origin
of the residual of `(c u, π)` is `c curl_z f + c' curl_z u + (c² - c) curl_z ((u · ∇) u)`.

Why it matters: this is the identity that both conclusions use, under the hypotheses in which
they are stated: smoothness on a cylinder before the singular time, for every pressure `π`.
Proof idea: smoothness on the open cylinder gives the differentiability of the slices that
`curlZ_residual_cut` asks at the origin, and the residual of `(u, p)` agrees with `f` near the
origin, so the two have the same vertical curl. -/
theorem curlZ_cut_origin (hρ : 0 < ρ)
    (hu : ContDiffOn ℝ ∞ u (Ioo T 1 ×ˢ Metric.ball (0 : Space) ρ))
    (hp : ContDiffOn ℝ ∞ p (Ioo T 1 ×ˢ Metric.ball (0 : Space) ρ))
    (hπ : ContDiffOn ℝ ∞ π (Ioo T 1 ×ˢ Metric.ball (0 : Space) ρ))
    (hf : ContDiff ℝ ∞ f)
    (hres : ∀ z ∈ Ioo T 1 ×ˢ Metric.ball (0 : Space) ρ, navierStokesResidual ν u p z.1 z.2 = f z)
    {t : ℝ} (ht : t ∈ Ioo T 1) (hc : DifferentiableAt ℝ c t) :
    curlZ (fun z ↦ navierStokesResidual ν (cut c u) π z.1 z.2) t 0 =
      c t * curlZ f t 0 + deriv c t * curlZ u t 0 +
        (c t ^ 2 - c t) * curlZ (fun z ↦ advection u z.1 z.2) t 0 := by
  have hΩ : IsOpen (Ioo T 1 ×ˢ Metric.ball (0 : Space) ρ) := isOpen_Ioo.prod Metric.isOpen_ball
  have hball : Metric.ball (0 : Space) ρ ∈ 𝓝 (0 : Space) := Metric.ball_mem_nhds 0 hρ
  have h0 : ((t, (0 : Space)) : SpaceTime) ∈ Ioo T 1 ×ˢ Metric.ball (0 : Space) ρ :=
    ⟨ht, Metric.mem_ball_self hρ⟩
  -- Smoothness on the open cylinder gives the differentiability of the slices near the origin.
  have hut : ∀ᶠ y in 𝓝 (0 : Space), DifferentiableAt ℝ (fun s : ℝ ↦ u (s, y)) t := by
    filter_upwards [hball] with y hy
    exact (slice_contDiffAt hΩ hu (t := t) (y := y) ⟨ht, hy⟩).2.differentiableAt (by simp)
  have hp' : ∀ᶠ y in 𝓝 (0 : Space), DifferentiableAt ℝ (fun w : Space ↦ p (t, w)) y := by
    filter_upwards [hball] with y hy
    exact (slice_contDiffAt hΩ hp (t := t) (y := y) ⟨ht, hy⟩).1.differentiableAt (by simp)
  have hπ' : ∀ᶠ y in 𝓝 (0 : Space), DifferentiableAt ℝ (fun w : Space ↦ π (t, w)) y := by
    filter_upwards [hball] with y hy
    exact (slice_contDiffAt hΩ hπ (t := t) (y := y) ⟨ht, hy⟩).1.differentiableAt (by simp)
  -- Near the origin the residual of `(u, p)` is the smooth field `f`.
  have hgerm : (fun y : Space ↦ navierStokesResidual ν u p t y) =ᶠ[𝓝 (0 : Space)]
      fun y ↦ f (t, y) := by
    filter_upwards [hball] with y hy
    exact hres (t, y) ⟨ht, hy⟩
  have hfs : ContDiffAt ℝ ∞ (fun y : Space ↦ f (t, y)) 0 :=
    ContDiffAt.comp (0 : Space) hf.contDiffAt (contDiffAt_const.prodMk contDiffAt_id)
  have hR : DifferentiableAt ℝ (fun y : Space ↦ navierStokesResidual ν u p t y) 0 :=
    (hfs.differentiableAt (by simp)).congr_of_eventuallyEq hgerm
  have hus := (slice_contDiffAt hΩ hu h0).1
  have hu0 : DifferentiableAt ℝ (fun y : Space ↦ u (t, y)) 0 := hus.differentiableAt (by simp)
  have hN : DifferentiableAt ℝ (fun y : Space ↦ advection u t y) 0 := by
    have hd : ContDiffAt ℝ ∞ (fderiv ℝ (fun y : Space ↦ u (t, y))) 0 :=
      hus.fderiv_right (m := ∞) (by simp)
    exact (hd.clm_apply hus).differentiableAt (by simp)
  have hq : ContDiffAt ℝ 2 (fun y : Space ↦ π (t, y) - c t * p (t, y)) 0 :=
    ((slice_contDiffAt hΩ hπ h0).1.sub
      (contDiffAt_const.mul (slice_contDiffAt hΩ hp h0).1)).of_le (by simp)
  rw [curlZ_residual_cut ν hc hut hp' hπ' hR hu0 hN hq,
    curlZ_congr (w₁ := fun z ↦ navierStokesResidual ν u p z.1 z.2) (w₂ := f) hgerm]

/-- **With the same force, a multiple whose factor has a nonzero limit at the singular time
equals the flow near that time.** Let `u` have `OriginCurl u h α κ T`, let `ρ > 0`, let `u`, `p`
and a second pressure `π` be smooth on `(T, 1) × B(0, ρ)`, and let the residual of `(u, p)` equal
there a field `f` that is smooth on all of space-time. Let `c` be differentiable on `(T, 1)` with
a nonzero limit at `1`. If the residual of `(c u, π)` also equals `f` on `(T, 1) × B(0, ρ)`, then
`c = 1` on some interval `(T', 1)`. In particular the limit of `c` is `1`: no factor with a limit
other than `0` and `1` is compatible with the same force. The pressure `π` is any pressure that
is smooth on that set.

Why it matters: among the multiples `c(t) u` of such a flow with `c → c₀ ≠ 0` as `t ↑ 1`, with any
pressure, the force fixes the factor near the singular time. The statement is local: it uses the
equations on the cylinder only, no initial value and no energy. It is not a stability statement.
Proof idea: with the same force, the curl identity at the origin (`curlZ_cut_origin`) and the
two formulas of `OriginCurl` give
`2 α (1 - t) c' = (c - 1) (2 α κ c - (1 - t)^(2 + h) curl_z f)`. In the variable `τ = 1 - t` this
is the equation of `eq_one_of_ode`, with an error that tends to zero because `curl_z f` is
continuous at `t = 1`. -/
@[answers perturbation : all]
theorem eq_one_of_same_force (hρ : 0 < ρ) (tr : OriginCurl u h α κ T)
    (hu : ContDiffOn ℝ ∞ u (Ioo T 1 ×ˢ Metric.ball (0 : Space) ρ))
    (hp : ContDiffOn ℝ ∞ p (Ioo T 1 ×ˢ Metric.ball (0 : Space) ρ))
    (hπ : ContDiffOn ℝ ∞ π (Ioo T 1 ×ˢ Metric.ball (0 : Space) ρ))
    (hf : ContDiff ℝ ∞ f)
    (hres : ∀ z ∈ Ioo T 1 ×ˢ Metric.ball (0 : Space) ρ, navierStokesResidual ν u p z.1 z.2 = f z)
    (hc : ∀ t ∈ Ioo T 1, DifferentiableAt ℝ c t) {c₀ : ℝ} (hlim : Tendsto c (𝓝[<] 1) (𝓝 c₀))
    (hc₀ : c₀ ≠ 0)
    (hsame : ∀ z ∈ Ioo T 1 ×ˢ Metric.ball (0 : Space) ρ,
      navierStokesResidual ν (cut c u) π z.1 z.2 = f z) :
    ∃ T' : ℝ, T' < 1 ∧ ∀ t : ℝ, T' < t → t < 1 → c t = 1 := by
  have hT := tr.lt_one
  have hα := tr.alpha_ne
  have hball : Metric.ball (0 : Space) ρ ∈ 𝓝 (0 : Space) := Metric.ball_mem_nhds 0 hρ
  -- the identity at each time, cleared of denominators
  have hid (t : ℝ) (ht : t ∈ Ioo T 1) :
      2 * α * ((1 - t) * deriv c t) =
        (c t - 1) * (2 * α * κ * c t - (1 - t) ^ (2 + h) * curlZ f t 0) := by
    have hτ : 0 < 1 - t := sub_pos.2 ht.2
    have h1 := curlZ_cut_origin (π := π) hρ hu hp hπ hf hres ht (hc t ht)
    have h2 : curlZ (fun z ↦ navierStokesResidual ν (cut c u) π z.1 z.2) t 0 = curlZ f t 0 :=
      curlZ_congr (by
        filter_upwards [hball] with y hy
        exact hsame (t, y) ⟨ht, hy⟩)
    rw [h2, tr.curl t ht.1 ht.2, tr.curl_advection t ht.1 ht.2] at h1
    have hp1 : (1 - t) ^ (-(1 + h)) = (1 - t) ^ (-(2 + h)) * (1 - t) := by
      rw [← Real.rpow_add_one hτ.ne']
      congr 1
      ring
    have hXY : (1 - t) ^ (-(2 + h)) * (1 - t) ^ (2 + h) = 1 := by
      rw [← Real.rpow_add hτ, neg_add_cancel, Real.rpow_zero]
    rw [hp1] at h1
    linear_combination (-(1 - t) ^ (2 + h)) * h1 -
      (2 * α * ((1 - t) * deriv c t) - 2 * α * κ * c t * (c t - 1)) * hXY
  -- pass to the variable `τ = 1 - t`
  set τ₀ : ℝ := (1 - T) / 2 with hτ₀def
  have hτ₀ : 0 < τ₀ := by
    rw [hτ₀def]
    linarith
  have hmem (τ : ℝ) (hτ : τ ∈ Ioc 0 τ₀) : 1 - τ ∈ Ioo T 1 := by
    rw [hτ₀def] at hτ
    exact ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
  let C : ℝ → ℝ := fun τ ↦ c (1 - τ)
  let C' : ℝ → ℝ := fun τ ↦ -deriv c (1 - τ)
  let E : ℝ → ℝ := fun τ ↦ τ ^ (2 + h) * (curlZ f (1 - τ) 0 / (2 * α))
  -- The equation of `C τ = c (1 - τ)`: `τ C' = (C - 1) (-κ C + E)`.
  have hC (τ : ℝ) (hτ : τ ∈ Ioc 0 τ₀) : HasDerivAt C (C' τ) τ := by
    have hd := (hc (1 - τ) (hmem τ hτ)).hasDerivAt
    have hi : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) τ := by
      simpa using (hasDerivAt_id τ).const_sub 1
    have := hd.comp τ hi
    simpa [C, C', Function.comp_def] using this
  have hode (τ : ℝ) (hτ : τ ∈ Ioc 0 τ₀) : τ * C' τ = (C τ - 1) * (-κ * C τ + E τ) := by
    have h2α : (2 * α) ≠ 0 := mul_ne_zero two_ne_zero hα
    have hi := hid (1 - τ) (hmem τ hτ)
    rw [sub_sub_cancel] at hi
    have hE : E τ * (2 * α) = τ ^ (2 + h) * curlZ f (1 - τ) 0 := by
      simp only [E]
      field_simp
    have hCτ : C τ = c (1 - τ) := rfl
    have hC'τ : C' τ = -deriv c (1 - τ) := rfl
    apply mul_left_cancel₀ h2α
    rw [hCτ, hC'τ]
    linear_combination (-1 : ℝ) * hi - (c (1 - τ) - 1) * hE
  -- The error `E` tends to zero, because `curl_z f` is continuous at `t = 1`, and `C` has the
  -- limit of `c`.
  have hsub : Tendsto (fun τ : ℝ ↦ 1 - τ) (𝓝[>] 0) (𝓝[<] 1) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have : Tendsto (fun τ : ℝ ↦ 1 - τ) (𝓝 0) (𝓝 (1 - 0)) :=
        (continuous_const.sub continuous_id).tendsto 0
      simpa using this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with τ hτ
      exact sub_lt_self 1 (mem_Ioi.1 hτ)
  have hE : Tendsto E (𝓝[>] 0) (𝓝 0) := by
    have hpow : Tendsto (fun τ : ℝ ↦ τ ^ (2 + h)) (𝓝[>] 0) (𝓝 0) := by
      have hh := tr.h_pos
      have hcont := (Real.continuousAt_rpow_const 0 (2 + h) (Or.inr (by linarith))).tendsto
      rw [Real.zero_rpow (by linarith)] at hcont
      exact hcont.mono_left nhdsWithin_le_nhds
    have hcurl : Tendsto (fun τ : ℝ ↦ curlZ f (1 - τ) 0 / (2 * α)) (𝓝[>] 0)
        (𝓝 (curlZ f 1 0 / (2 * α))) := by
      have hcf : ContinuousAt (fun t ↦ curlZ f t 0) 1 :=
        (contDiffAt_curlZ hf.contDiffAt).continuousAt
      exact ((hcf.tendsto.mono_left nhdsWithin_le_nhds).comp hsub).div_const _
    simpa using hpow.mul hcurl
  have hlimC : Tendsto C (𝓝[>] 0) (𝓝 c₀) := hlim.comp hsub
  obtain ⟨τ₁, hτ₁, hone⟩ :=
    eq_one_of_ode tr.kappa_pos hτ₀ hC hode hE hlimC hc₀
  refine ⟨1 - τ₁, by linarith [hτ₁.1], fun t htT ht1 ↦ ?_⟩
  have := hone (1 - t) ⟨by linarith, by linarith⟩
  simpa [C] using this

/-- **A smooth force forces a flat amplitude error.** Let `u` have `OriginCurl u h α κ T`, let
`ρ > 0`, let `u`, `p` and a second pressure `π` be smooth on `(T, 1) × B(0, ρ)`, and let the
residual of `(u, p)` equal there a field `f` that is smooth on all of space-time. Let `c` be
smooth at `1` with `c 1 ≠ 0`, and let the residual of `(c u, π)` agree on `(T, 1) × B(0, ρ)` with
a field `g` that is smooth at the singular point `(1, 0)`. Then every derivative of `c - 1`
vanishes at `1`; in particular `c 1 = 1`. The pressure `π` is any pressure that is smooth on that
set.

Why it matters: a multiple whose force extends smoothly to the singular point, with any
pressure and a factor that is smooth at `1` with `c 1 ≠ 0`, has a factor that agrees with `1` to
infinite order at the singular time. The statement does not give `c = 1`.
Proof idea: by the curl identity at the origin, the function `curl_z g - c curl_z f`, which is
smooth at `1`, equals `|t - 1|^(-(2 + h))` times `2 α ((1 - t) c' - κ (c² - c))` for `t < 1`. The
exponent is not an integer, so the cofactor is flat at `1`
(`NavierStokes.ScalarRigidity.iteratedDeriv_factor_eq_zero`), and `flat_of_bracket` gives the
flatness of `c - 1`. -/
@[answers perturbation : all]
theorem sub_one_flat_of_smooth_force (hρ : 0 < ρ) (tr : OriginCurl u h α κ T)
    (hu : ContDiffOn ℝ ∞ u (Ioo T 1 ×ˢ Metric.ball (0 : Space) ρ))
    (hp : ContDiffOn ℝ ∞ p (Ioo T 1 ×ˢ Metric.ball (0 : Space) ρ))
    (hπ : ContDiffOn ℝ ∞ π (Ioo T 1 ×ˢ Metric.ball (0 : Space) ρ))
    (hf : ContDiff ℝ ∞ f)
    (hres : ∀ z ∈ Ioo T 1 ×ˢ Metric.ball (0 : Space) ρ, navierStokesResidual ν u p z.1 z.2 = f z)
    (hc : ContDiffAt ℝ ∞ c 1) (hc1 : c 1 ≠ 0) {g : VelocityField}
    (hg : ContDiffAt ℝ ∞ g ((1 : ℝ), (0 : Space)))
    (hforce : ∀ z ∈ Ioo T 1 ×ˢ Metric.ball (0 : Space) ρ,
      navierStokesResidual ν (cut c u) π z.1 z.2 = g z) (m : ℕ) :
    iteratedDeriv m (fun t ↦ c t - 1) 1 = 0 := by
  have hT := tr.lt_one
  have hα := tr.alpha_ne
  have hh := tr.h_pos
  have hh1 := tr.h_lt
  have hball : Metric.ball (0 : Space) ρ ∈ 𝓝 (0 : Space) := Metric.ball_mem_nhds 0 hρ
  have hdc : ContDiffAt ℝ ∞ (deriv c) 1 := hc.derivWithin (m := ∞) (by simp)
  -- `Ψ` is the side of the curl identity with the forces, `Φ` the cofactor of the power; both
  -- are smooth at `1`.
  let Ψ : ℝ → ℝ := fun t ↦ curlZ g t 0 - c t * curlZ f t 0
  let Φ : ℝ → ℝ := fun t ↦ 2 * α * ((1 - t) * deriv c t - κ * (c t ^ 2 - c t))
  have hΨ : ContDiffAt ℝ ∞ Ψ 1 :=
    (contDiffAt_curlZ hg).sub (hc.mul (contDiffAt_curlZ hf.contDiffAt))
  have hΦ : ContDiffAt ℝ ∞ Φ 1 :=
    contDiffAt_const.mul (((contDiffAt_const.sub contDiffAt_id).mul hdc).sub
      (contDiffAt_const.mul ((hc.pow 2).sub hc)))
  have hc1' : ContDiffAt ℝ 1 c 1 := hc.of_le (mod_cast le_top)
  have hdiff : ∀ᶠ t in 𝓝[<] (1 : ℝ), DifferentiableAt ℝ c t :=
    mem_nhdsWithin_of_mem_nhds
      ((hc1'.eventually (by simp)).mono fun t ht ↦ ht.differentiableAt one_ne_zero)
  -- For `t < 1` close to `1` the curl identity reads `Ψ = |t - 1|^(-(2 + h)) Φ`.
  have hev : ∀ᶠ t in 𝓝[<] (1 : ℝ), Ψ t = |t - 1| ^ (-(2 + h)) • Φ t := by
    filter_upwards [hdiff, self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hT)]
      with t hct ht1 htT
    have ht : t ∈ Ioo T 1 := ⟨mem_Ioi.1 htT, mem_Iio.1 ht1⟩
    have hτ : 0 < 1 - t := sub_pos.2 ht.2
    have h1 := curlZ_cut_origin (π := π) hρ hu hp hπ hf hres ht hct
    have h2 : curlZ (fun z ↦ navierStokesResidual ν (cut c u) π z.1 z.2) t 0 = curlZ g t 0 :=
      curlZ_congr (by
        filter_upwards [hball] with y hy
        exact hforce (t, y) ⟨ht, hy⟩)
    rw [h2, tr.curl t ht.1 ht.2, tr.curl_advection t ht.1 ht.2] at h1
    have hp1 : (1 - t) ^ (-(1 + h)) = (1 - t) ^ (-(2 + h)) * (1 - t) := by
      rw [← Real.rpow_add_one hτ.ne']
      congr 1
      ring
    have habs : |t - 1| = 1 - t := by
      rw [abs_sub_comm, abs_of_pos hτ]
    simp only [Ψ, Φ, smul_eq_mul, habs]
    rw [h1, hp1]
    ring
  have hl : 𝓝[<] (1 : ℝ) ≤ 𝓝[≠] (1 : ℝ) :=
    nhdsWithin_mono _ fun x hx ↦ ne_of_lt (mem_Iio.1 hx)
  -- The exponent `-(2 + h)` is not an integer, so every derivative of `Φ` vanishes at `1`.
  have hb : ∀ n : ℤ, -(2 + h) ≠ n := by
    intro n hn
    have h3 : ((-3 : ℤ) : ℝ) < n := by
      rw [← hn]
      push_cast
      linarith
    have h2 : (n : ℝ) < ((-2 : ℤ) : ℝ) := by
      rw [← hn]
      push_cast
      linarith
    have h3' : (-3 : ℤ) < n := by exact_mod_cast h3
    have h2' : n < (-2 : ℤ) := by exact_mod_cast h2
    omega
  have hflat := fun n : ℕ ↦
    NavierStokes.ScalarRigidity.iteratedDeriv_factor_eq_zero hl hb hΦ hΨ hev n
  -- the bracket of `ψ = c - 1` is `Φ / (2 α)`
  have hψ : ContDiffAt ℝ ∞ (fun t ↦ c t - 1) 1 := hc.sub contDiffAt_const
  have hbr : (fun t ↦ (1 - t) * deriv (fun s ↦ c s - 1) t -
      κ * ((1 + (c t - 1)) * (c t - 1))) = fun t ↦ (2 * α)⁻¹ * Φ t := by
    funext t
    have h2α : (2 * α) ≠ 0 := mul_ne_zero two_ne_zero hα
    simp only [Φ, deriv_sub_const]
    field_simp
    ring
  refine flat_of_bracket tr.kappa_pos hψ (by simpa using hc1) (fun n ↦ ?_) m
  rw [hbr, iteratedDeriv_const_mul_field, hflat n, mul_zero]

end Rigidity

end AxisCurl

end NavierStokesR3
