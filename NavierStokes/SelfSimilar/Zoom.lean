/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
import NavierStokes.LeiRen.HeatExterior
import NavierStokes.Robustness.OriginStrain
import NavierStokes.Robustness.Rescaling
import NavierStokes.SelfSimilar.Basic
import Questions.NavierStokes

/-!
# The exactly self-similar pieces of the flow, and its zoom at the singular point

## Motivation

On which parts of a neighbourhood of the singular point is the flow exactly self-similar, and
what does a zoom see there? This is a part of question `zoom` (Hou's fifth question) and of
the thought experiment `zoom` of the site (zoom into the singular point). This file proves the
positive half on two pieces: near the singular point the velocity of the forced Navier–Stokes
blowup is exactly self-similar in the heat exterior, the outer part of the zoom window, and on
the axis, and the zoom at the singular point is stationary on the first and converges on the
second. The core off the axis and the active annulus, where the waves are, are not covered
here.

## The idea

Let `u` be the velocity of the construction, `q` the similarity scale, `h` the exponent of the
profile and `K` the swirl threshold, the constant beyond which the flow is the heat swirl. Near
the singular point:

* **The heat exterior.** Where `r² / 2 > K q` the velocity is the heat swirl, and the heat
  swirl is exactly self-similar with length exponent `1/2`:
  `u (t, x) = (1 - t)^(-(1/2 + h)) • 𝓗 ((1 - t)^(-1/2) • x)`, with `𝓗` the heat swirl at time
  `0`. The heat swirl depends on `s = r² / 2` and `1 - t` through `s^(-(1/2 + h)) H(2 (1 - t) / s)`.
* **The axis.** On the axis the velocity is the base velocity, which there is
  `q^(-(1/2 + h)) (4 η + j) e_z`; the similarity variables `q` and `η` are homogeneous, so
  `u (t, (0, 0, z)) = (1 - t)^(-(1/2 + h)) • u_B (0, (0, 0, (1 - t)^(-(1/2 - h)) z))`: exactly
  self-similar with length exponent `1/2 - h`.

The two pieces have the same speed exponent `1/2 + h` and two different length exponents. The
zoom `zoom (1/2 + h) (1/2) u τ y = τ^(1/2 + h) • u (1 - τ, √τ • y)` looks at the flow at the
length `√τ` and the speed `τ^(-(1/2 + h))`, at the remaining time `τ`. In the heat exterior it
does not move at late times: it equals `𝓗 y`. On the axis it reads the axial profile through
a window that closes like `τ^h`: at `y = (0, 0, s)` it equals `u_B (0, (0, 0, τ^h s))`. So it
tends to `j e_z`; for every fixed `s ≠ 0` the difference, divided by `τ^h s`, tends to `4 e_z`.
At each point of the axis other than the origin the convergence is at the rate `τ^h` and no
faster, with `0 < h ≤ 1/1000`.

## Main results

`K` is `AnalyticCore.swirlThreshold`. The named velocity is `StageWindow.velocity B N0 hN a` at
viscosity one, for every budget `B`, every threshold `N0` above the geometric threshold and
every strictly increasing schedule `a` with `a₀ > 0`, or `NavierStokesR3.scheduleVelocity ν a`
where a viscosity appears. The zoom is `zoom (1/2 + h) (1/2) u τ y`.

* **definition** `NavierStokes.SelfSimilar.heatProfile`: the heat swirl with constant `C` and
  exponent `h` at time `0`.
* **definition** `NavierStokes.SelfSimilar.axis`: the points `(t, (0, 0, s))` with `t < 1`.
* **family** `NavierStokes.SelfSimilar.heatVelocity_selfSimilarOn`: for all real `C`, `h`, the
  heat swirl `BaseExterior.heatVelocity C h` is `field (1/2 + h) (1/2) (heatProfile C h)` at
  every time `t < 1` and every point, the axis included.
* **family** `NavierStokes.SelfSimilar.base_axis_selfSimilarOn`: for every base flow of
  Section 5 of the paper, the base velocity is `field (1/2 + h) (1/2 - h) (u_B (0, ·))` on the
  axis, at every time `t < 1`.
* **family** `NavierStokes.SelfSimilar.fields_exterior_selfSimilarOn`: there is `ε > 0` such
  that the named velocity at viscosity one is `field (1/2 + h) (1/2) 𝓗` at the points of the
  cylinder `1 - ε < t < 1`, `‖x‖ < ε` with `K q < r² / 2`, the heat exterior.
* **family** `NavierStokes.SelfSimilar.fields_axis_selfSimilarOn`: there is `ε > 0` such that
  the named velocity at viscosity one is `field (1/2 + h) (1/2 - h) (u_B (0, ·))` at the points
  of the axis in that cylinder. The set is the axis, not an open set of space.
* **family** `NavierStokes.SelfSimilar.scheduleVelocity_exterior_selfSimilarOn`: the statement
  on the heat exterior for `NavierStokesR3.scheduleVelocity ν a`, with the rescaled profile
  and set, and one `ε` for all `ν`.
* **family** `NavierStokes.SelfSimilar.scheduleVelocity_axis_selfSimilarOn`: the statement on
  the axis for `NavierStokesR3.scheduleVelocity ν a`. The two are stated for every real `ν`
  and say something about the flow for `ν > 0` (for `ν ≤ 0` the field is zero: the exterior
  set is empty and the statement on the axis is `0 = 0`).
* **general lemma** `NavierStokes.SelfSimilar.zoom_similarity`: for `0 < h < 1/2`, `τ > 0`, `R ≥ 0`,
  `‖y‖ ≤ R` and `R τ^h ≤ η₀ < 1`, at the point `(1 - τ, √τ • y)` one has
  `τ ≤ q ≤ τ / (1 - η₀²)` and `|η| ≤ η₀`.
* **family** `NavierStokes.SelfSimilar.zoom_exterior`: for the named velocity at viscosity
  one, every `κ > K` and every `R` there is `τ₀ > 0` such that for `0 < τ < τ₀` the zoom equals
  `heatProfile` at every `y` with `‖y‖ ≤ R` and `(y₀² + y₁²) / 2 ≥ κ` (there are such `y` when
  `R ≥ √(2 κ)`).
* **family** `NavierStokes.SelfSimilar.zoom_axis`: for the named velocity at viscosity one and
  small `τ`, the zoom at `(0, 0, s)` is the axial profile at `τ^h s`.
* **family** `NavierStokes.SelfSimilar.tendsto_zoom_axis`: for the same field and every real
  `s`, the zoom at `(0, 0, s)` tends to `j e_z` as `τ ↓ 0`.
* **family** `NavierStokes.SelfSimilar.tendsto_zoom_axis_slope`: for the same field and every
  `s ≠ 0`, the difference of the zoom at `(0, 0, s)` and `j e_z`, divided by `τ^h s`, tends to
  `4 e_z`. The statement is pointwise in `s`.
* **general lemma** `NavierStokes.SelfSimilar.zoom_eq_parabolic`: for every velocity field, every
  real `h` and `0 < τ ≤ 1`, the zoom is `τ^h` times the parabolic zoom.
* **general lemma** `NavierStokes.SelfSimilar.tendsto_norm_parabolic_of_tendsto_zoom`: for every
  velocity field and every `h > 0`, where the zoom has a nonzero limit, the norm of the
  parabolic zoom tends to infinity.
* **family** `NavierStokes.SelfSimilar.tendsto_norm_parabolic_origin`: the parabolic zoom of
  the named velocity at viscosity one is unbounded at the origin as `τ ↓ 0`.
* **family** `NavierStokes.SelfSimilar.tendsto_norm_parabolic_scheduleVelocity`: the same for
  `NavierStokesR3.scheduleVelocity ν a` at every viscosity `ν > 0`. At the origin the rate of
  the blowup is not the rate of the scaling of the equations. The statement is at the origin
  only.

## Relations

* Uses `NavierStokes.LeiRen.HeatExterior.exists_fields_cylinder` (the fields are the heat
  swirl in the heat exterior and the base fields off the active annulus),
  `NavierStokes.OriginStrain.velocity_axis` and
  `NavierStokes.OriginStrain.hasDerivAt_velocity_axis` (the base velocity on the axis),
  `NavierStokes.SimilarityHomogeneity.coordinateQ_scale_h` and
  `NavierStokes.SimilarityHomogeneity.coordinateEta_scale_h` (the homogeneity of the
  similarity variables), `NavierStokes.CriticalNorms.box_similarity`,
  `NavierStokes.AnnularSlowBase.origin`, and `SelfSimilarOn.zoom_eq`, `SelfSimilarOn.rescale`
  of `NavierStokes/SelfSimilar/Basic.lean`.
* Puts `NavierStokes.LeiRen.HeatExterior.exists_fields_cylinder` (the velocity is the heat
  swirl in the heat exterior) in self-similar form; the exact speed
  `rateConstant X · (1 - t)^(-(1/2 + h))` on the circles `z = 0`, `r² / 2 = X (1 - t)` of
  `NavierStokes.LeiRen.HeatExterior.exists_fields_eq_heat_of_curve` is the norm of that form.
* `zoom_eq_parabolic` links the zoom, for `0 < τ ≤ 1`, to
  `NavierStokesR3.ParabolicScaling.velocity` of
  `NavierStokes/R3/Scaling/Parabolic/Definitions.lean`, the zoom at the scaling of the
  equations, which `NavierStokes/Robustness/Rescaling.lean` studies. By
  `NavierStokes.Experiments.Zoom.exists_zoom_origin` that zoom has the speed `l^(-2h) j` at the
  origin, for the flows with `NavierStokesR3.RefinedProperties`; the factor `τ^h = l^(2h)` is
  what makes the zoom of this file converge (`tendsto_zoom_axis`).
  `tendsto_norm_parabolic_origin` is the divergence as a limit statement for the named
  velocity, a corollary of `tendsto_norm_parabolic_of_tendsto_zoom` and `tendsto_zoom_axis`.
* The length exponents `1/2` and `1/2 - h` of the two pieces are the two readings of
  `NavierStokes/SelfSimilar/NotSelfSimilar.lean`; by `scheduleVelocity_not_selfSimilarOn` of
  `NavierStokes/SelfSimilar/OriginGradient.lean` no single form covers a cylinder.
* The viscosity versions are `SelfSimilarOn.rescale` applied to the viscosity-one versions;
  `tendsto_zoom_axis` is `zoom_axis` and the continuity of the axial profile.
* Inside the file: `fields_exterior_selfSimilarOn` is `heatVelocity_selfSimilarOn` where the
  velocity is the heat swirl, and `fields_axis_selfSimilarOn` is `base_axis_selfSimilarOn`
  where it is the base velocity; `zoom_exterior` and `zoom_axis` are `SelfSimilarOn.zoom_eq`
  for these two pieces; `tendsto_zoom_axis_slope` is `zoom_axis` and the derivative of the
  axial profile at the origin.
* Used by `NavierStokes/SelfSimilar/ProfileZoom.lean` (`zoom_similarity`) and by
  `NavierStokes/SelfSimilar/ZoomLimit.lean` (`zoom_exterior` for the heat exterior, and
  `tendsto_zoom_axis_slope` for `tendsto_zoom_sub_zoomLimit_slope`: the rate `τ^h` of the zoom
  limit is attained on the axis).

## What stays open

This module establishes no limit of the zoom of the velocity where `X_a ≤ r² / (2 q) ≤ K`. In
the active annulus `[X_a, X_b]` the velocity contains the waves, and this module supplies no
estimate of the waves relative to `q^(-(1/2 + h))`; between `X_b` and `K`, and in the core
`r² / (2 q) < X_a` off the axis, the velocity is the base velocity, and whether it has an
exact self-similar form there is not decided here (for its expansion see
`NavierStokes/SelfSimilar/BaseZoom.lean`). The two pieces do not cover a neighbourhood of the
singular point, and the axis is not an open set of space: the statements do not say that the
flow is self-similar near every point. The zoom statements are at viscosity one, except
`tendsto_norm_parabolic_scheduleVelocity`; `zoom_rescale` carries them to a viscosity `ν`. The
divergence of the parabolic zoom is proved at the origin only. The time `τ₀` and the radius `ε`
are existential, and the rate on the axis is pointwise in `s`. The exact identities for the
heat swirl hold for all real `C` and `h` with the conventions of Lean for division by zero and
real powers; they do not say that the heat swirl is smooth or solves an equation.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Section 2.1: the scales of the core; (3.2): the similarity variables; (4.29): the heat
  exterior; (B.1): the axial datum `4 η + j₀`.
-/

noncomputable section

open Set Filter
open scoped Topology

namespace NavierStokes.SelfSimilar

open ProblemStatement AxisymmetricFields CorrectionInitialization
open NavierStokesR3 (scheduleVelocity)
open NavierStokesR3.ViscosityScaling (scaledVelocity)

/-! ## The heat swirl is exactly self-similar -/

/-- The heat swirl with constant `C` and exponent `h` at time `0`: the profile of the heat
swirl in its self-similar form (`heatVelocity_selfSimilarOn`). -/
def heatProfile (C h : ℝ) : ℝ^3 → ℝ^3 := fun y ↦ BaseExterior.heatVelocity C h (0, y)

/-- **The heat swirl is exactly self-similar.** For all real `C` and `h`, at every time `t < 1`
and every point `x`,
`heatVelocity C h (t, x) = (1 - t)^(-(1/2 + h)) • heatVelocity C h (0, (1 - t)^(-1/2) • x)`:
the heat swirl is the field with speed exponent `1/2 + h`, length exponent `1/2` and the profile
`heatProfile C h`.

Why it matters: the outer part of the flow is an exact self-similar field with the speed exponent
`1/2 + h`, which the scaling of the Navier–Stokes equations does not give; a pure swirl solves a
linear equation, so its exponent is free. Idea of the proof: the swirl is
`C s^(-(1/2 + h)) H(2 (1 - t) / s) / √(2 s) · (-x₁, x₀, 0)` with `s = (x₀² + x₁²) / 2`; under
`x ↦ (1 - t)^(-1/2) x` the powers of `1 - t` cancel. -/
@[answers zoom : family]
theorem heatVelocity_selfSimilarOn (C h : ℝ) :
    SelfSimilarOn (BaseExterior.heatVelocity C h) (1 / 2 + h) (1 / 2) (heatProfile C h)
      {z | z.1 < 1} := by
  rintro ⟨t, x⟩ (ht : t < 1)
  have hτ : 0 < 1 - t := sub_pos.2 ht
  have hs : 0 ≤ radialEnergy x := radialEnergy_nonneg x
  -- the swirl coefficient `C s^(-(1/2 + h)) H(2 (1 - t) / s) / √(2 s)`, at every point
  have hcoef : ∀ (t' : ℝ) (x' : ℝ^3), BaseExterior.heatCoefficient C h (profilePoint t' x') =
      C * (radialEnergy x' ^ (-(1 / 2 + h)) *
        RadialHeatProfile.profile (1 + h) (2 * (1 - t') / radialEnergy x')) /
          Real.sqrt (2 * radialEnergy x') := fun t' x' ↦ by
    rw [BaseExterior.heatCoefficient_eq]
    simp only [TerminalStress.physicalHeat, RadialHeatProfile.spatialProfile,
      RadialHeatProfile.spatialExponent, profilePoint]
    rw [show (1 : ℝ) / 2 - (1 + h) = -(1 / 2 + h) by ring]
  have hc2 : ((1 - t) ^ (-(1 / 2 : ℝ))) ^ 2 = (1 - t)⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hτ.le]
    norm_num [Real.rpow_neg_one]
  have hrc : Real.sqrt (1 - t) * (1 - t) ^ (-(1 / 2 : ℝ)) = 1 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hτ]
    norm_num
  have hPQ : (1 - t) ^ (-(1 / 2 + h)) * (1 - t) ^ (1 / 2 + h) = 1 := by
    rw [← Real.rpow_add hτ, neg_add_cancel, Real.rpow_zero]
  have hang : BaseResidual.angularVector ((0 : ℝ), (1 - t) ^ (-(1 / 2 : ℝ)) • x) =
      (1 - t) ^ (-(1 / 2 : ℝ)) • BaseResidual.angularVector (t, x) := by
    simp only [BaseResidual.angularVector, PiLp.smul_apply, smul_eq_mul, smul_add, smul_smul,
      neg_smul, smul_neg]
  have hpow : ((1 - t)⁻¹ * radialEnergy x) ^ (-(1 / 2 + h)) =
      (1 - t) ^ (1 / 2 + h) * radialEnergy x ^ (-(1 / 2 + h)) := by
    rw [Real.mul_rpow (inv_nonneg.2 hτ.le) hs, Real.inv_rpow hτ.le, ← Real.rpow_neg hτ.le,
      neg_neg]
  have harg : 2 * (1 - 0) / ((1 - t)⁻¹ * radialEnergy x) = 2 * (1 - t) / radialEnergy x := by
    rw [sub_zero, mul_one, div_eq_mul_inv, mul_inv, inv_inv, div_eq_mul_inv, mul_assoc]
  have hsqrt : Real.sqrt (2 * ((1 - t)⁻¹ * radialEnergy x)) =
      (Real.sqrt (1 - t))⁻¹ * Real.sqrt (2 * radialEnergy x) := by
    rw [show 2 * ((1 - t)⁻¹ * radialEnergy x) = (1 - t)⁻¹ * (2 * radialEnergy x) by ring,
      Real.sqrt_mul (inv_nonneg.2 hτ.le), Real.sqrt_inv]
  rw [field_apply, heatProfile, BaseExterior.heatVelocity_eq_angularVector,
    BaseExterior.heatVelocity_eq_angularVector, hang, smul_smul, smul_smul]
  congr 1
  change BaseExterior.heatCoefficient C h (profilePoint t x) =
    (1 - t) ^ (-(1 / 2 + h)) *
        BaseExterior.heatCoefficient C h (profilePoint 0 ((1 - t) ^ (-(1 / 2 : ℝ)) • x)) *
      (1 - t) ^ (-(1 / 2 : ℝ))
  rw [hcoef, hcoef, LeiRen.HeatExterior.radialEnergy_smul, hc2, hpow, harg, hsqrt]
  generalize radialEnergy x ^ (-(1 / 2 + h)) = S
  generalize RadialHeatProfile.profile (1 + h) (2 * (1 - t) / radialEnergy x) = Hh
  generalize Real.sqrt (2 * radialEnergy x) = R
  generalize (1 - t) ^ (-(1 / 2 + h)) = P at hPQ ⊢
  generalize (1 - t) ^ (1 / 2 + h) = Q at hPQ ⊢
  generalize (1 - t) ^ (-(1 / 2 : ℝ)) = c at hrc ⊢
  generalize Real.sqrt (1 - t) = r at hrc ⊢
  rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv, inv_inv]
  linear_combination (-(C * S * Hh * R⁻¹ * (r * c))) * hPQ - (C * S * Hh * R⁻¹) * hrc

/-! ## The base velocity on the axis is exactly self-similar -/

/-- The axis before the singular time: the points `(t, (0, 0, s))` of space-time with
`t < 1`. -/
def axis : Set (ℝ × ℝ^3) := {z | z.1 < 1 ∧ ∃ s : ℝ, z.2 = s • coordinateVector 2}

section Base

variable {F : OutgoingProfile.Profile} {W : NominalProfile.Witness F}
  (H : NominalConeAssembly.Certificate W) {ld : ModulatedProfileAssembly.LoopData W}
  (v : ModulatedProfileAssembly.Witness ld)

/-- **The base velocity on the axis is exactly self-similar, with the axial length.** For
every base flow of Section 5, at every time `t < 1` and every height `z`,
`u_B (t, (0, 0, z)) = (1 - t)^(-(1/2 + h)) • u_B (0, (0, 0, (1 - t)^(-(1/2 - h)) z))`: on the
axis the base velocity is the field with speed exponent `1/2 + h`, length exponent `1/2 - h`
and the base velocity at time `0` as profile. Off the axis this is not claimed.

Why it matters: it is the second exact piece of the flow, with the axial length
`(1 - t)^(1/2 - h)` and not the diffusive length of the heat exterior.
Idea of the proof: on the axis the base velocity is `q^(-(1/2 + h)) (4 η + j) e_z`
(`OriginStrain.velocity_axis`), and `q` and `η` are homogeneous
(`SimilarityHomogeneity.coordinateQ_scale_h`, `SimilarityHomogeneity.coordinateEta_scale_h`). -/
theorem base_axis_selfSimilarOn (upper : ℝ) (B : ℕ) :
    SelfSimilarOn (AnnularSlowBase.velocity H v upper B) (1 / 2 + F.data.h) (1 / 2 - F.data.h)
      (fun y ↦ AnnularSlowBase.velocity H v upper B (0, y)) axis := by
  rintro ⟨t, x⟩ ⟨ht, s, rfl⟩
  have ht' : t < 1 := ht
  have hτ : 0 < 1 - t := sub_pos.2 ht'
  have hh := F.data.h_pos
  have hh1 := F.data.h_lt_half
  -- the height is `(1 - t)^(1/2 - h)` times the height of the point of the profile
  have hback : (1 - t) ^ CoordinateAlgebra.D F.data.h *
      ((1 - t) ^ (-(1 / 2 - F.data.h)) * s) = s := by
    unfold CoordinateAlgebra.D
    rw [← mul_assoc, ← Real.rpow_add hτ, add_neg_cancel, Real.rpow_zero, one_mul]
  have hq₀ := (SimilarityCoordinates.coordinateQ_spec (a := 2 * F.data.h) (by linarith)
    (by linarith) (p := ((1 : ℝ), (1 - t) ^ (-(1 / 2 - F.data.h)) * s)) one_pos).1
  -- the similarity scale is `1 - t` times the scale at the point of the profile
  have hQ : NaturalCore.physicalQ F.data.h (t, (0, s)) =
      (1 - t) * NaturalCore.physicalQ F.data.h (0, (0, (1 - t) ^ (-(1 / 2 - F.data.h)) * s)) := by
    have h1 := SimilarityHomogeneity.coordinateQ_scale_h hh hh1 hτ one_pos
      (z := (1 - t) ^ (-(1 / 2 - F.data.h)) * s)
    rw [mul_one, hback] at h1
    change SimilarityCoordinates.coordinateQ (2 * F.data.h) (1 - t, s) =
      (1 - t) * SimilarityCoordinates.coordinateQ (2 * F.data.h)
        (1 - 0, (1 - t) ^ (-(1 / 2 - F.data.h)) * s)
    rw [sub_zero]
    exact h1
  -- the similarity angle is the same at the two points
  have hE : NaturalCore.physicalEta F.data.h (t, (0, s)) =
      NaturalCore.physicalEta F.data.h (0, (0, (1 - t) ^ (-(1 / 2 - F.data.h)) * s)) := by
    have h1 := SimilarityHomogeneity.coordinateEta_scale_h hh hh1 hτ one_pos
      (z := (1 - t) ^ (-(1 / 2 - F.data.h)) * s)
    rw [mul_one, hback] at h1
    change SimilarityCoordinates.coordinateEta (2 * F.data.h) (1 - t, s) =
      SimilarityCoordinates.coordinateEta (2 * F.data.h)
        (1 - 0, (1 - t) ^ (-(1 / 2 - F.data.h)) * s)
    rw [sub_zero]
    exact h1
  -- both sides by the exact form of the base velocity on the axis
  rw [field_apply, smul_smul, OriginStrain.velocity_axis H v upper B ht' s,
    OriginStrain.velocity_axis H v upper B (by norm_num : (0 : ℝ) < 1), smul_smul, hQ, hE]
  congr 1
  have hq₀' : 0 < NaturalCore.physicalQ F.data.h
      (0, (0, (1 - t) ^ (-(1 / 2 - F.data.h)) * s)) := by
    change 0 < SimilarityCoordinates.coordinateQ (2 * F.data.h)
      (1 - 0, (1 - t) ^ (-(1 / 2 - F.data.h)) * s)
    rwa [sub_zero]
  rw [Real.mul_rpow hτ.le hq₀'.le]
  unfold CoordinateAlgebra.A
  ring

end Base

/-! ## The two pieces of the named velocity -/

section Fields

variable (B : ℕ) {N0 : ℕ} (hN : SelectedCarrierGeometry.geometricThreshold ≤ N0) {a : ℕ → ℕ}

/-- **The flow is exactly self-similar in its heat exterior.** Named field: the compact
velocity `u = StageWindow.velocity B N0 hN a`, for a strictly increasing schedule `a` with
`a₀ > 0`. There is `ε > 0` such that at every point `(t, x)` with `1 - ε < t < 1`, `‖x‖ < ε`
and `K q < r² / 2` (`K = AnalyticCore.swirlThreshold`, `q` the similarity scale at the point),

`u (t, x) = (1 - t)^(-(1/2 + h)) • 𝓗 ((1 - t)^(-1/2) • x)`,

with `h = SelectedPrimary.h` and `𝓗` the heat swirl of the profile of the construction at time
`0`. `ε` is existential (`LeiRen.HeatExterior.exists_fields_cylinder`).

Why it matters: on an open part of every neighbourhood of the singular point the flow is exactly
self-similar, with the diffusive length. Idea of the proof: there the velocity is the heat
swirl, and `heatVelocity_selfSimilarOn`. -/
@[answers zoom : family]
theorem fields_exterior_selfSimilarOn (hmono : StrictMono a) (ha0 : 0 < a 0) :
    ∃ ε : ℝ, 0 < ε ∧ SelfSimilarOn (StageWindow.velocity B N0 hN a) (1 / 2 + SelectedPrimary.h)
      (1 / 2)
      (heatProfile (BaseExterior.nominalHeatNormalization SelectedPrimary.nominal)
        SelectedPrimary.h)
      {z | 1 - ε < z.1 ∧ z.1 < 1 ∧ ‖z.2‖ < ε ∧
        AnalyticCore.swirlThreshold * PhysicalWaveSum.physicalQ SelectedPrimary.h z <
          radialEnergy z.2} := by
  obtain ⟨ε, hε, hcyl⟩ := LeiRen.HeatExterior.exists_fields_cylinder B hN hmono ha0
  refine ⟨ε, hε, fun z hz ↦ ?_⟩
  have h1 := ((hcyl z.1 hz.1 hz.2.1 z.2 hz.2.2.1).2 hz.2.2.2).1
  exact h1.trans (heatVelocity_selfSimilarOn _ _ (show z.1 < 1 from hz.2.1))

/-- **The flow is exactly self-similar on the axis, with the axial length.** Named field: the
compact velocity `u = StageWindow.velocity B N0 hN a`, for a strictly increasing schedule `a`
with `a₀ > 0`. There is `ε > 0` such that for `1 - ε < t < 1` and `|z| < ε`,

`u (t, (0, 0, z)) = (1 - t)^(-(1/2 + h)) • u_B (0, (0, 0, (1 - t)^(-(1/2 - h)) z))`,

with `h = SelectedPrimary.h` and `u_B` the base velocity of the construction. `ε` is
existential. The set of the statement is a part of the axis, not an open set of space.

Why it matters: on the axis the flow is exactly self-similar with the longer length
`(1 - t)^(1/2 - h)`: the two exact pieces have different length exponents. Idea of the proof:
on the axis the velocity is the base velocity, and `base_axis_selfSimilarOn`. -/
@[answers zoom : family]
theorem fields_axis_selfSimilarOn (hmono : StrictMono a) (ha0 : 0 < a 0) :
    ∃ ε : ℝ, 0 < ε ∧ SelfSimilarOn (StageWindow.velocity B N0 hN a) (1 / 2 + SelectedPrimary.h)
      (1 / 2 - SelectedPrimary.h)
      (fun y ↦ AnnularSlowBase.velocity SelectedPrimary.certificate SelectedPrimary.modulation
        SelectedPrimary.upper B (0, y))
      {z | 1 - ε < z.1 ∧ z.1 < 1 ∧ ‖z.2‖ < ε ∧ ∃ s : ℝ, z.2 = s • coordinateVector 2} := by
  have hh := SelectedPrimary.outgoing.data.h_pos
  have hh1 := SelectedPrimary.outgoing.data.h_lt_half
  obtain ⟨ε, hε, hcyl⟩ := LeiRen.HeatExterior.exists_fields_cylinder B hN hmono ha0
  refine ⟨ε, hε, fun z hz ↦ ?_⟩
  obtain ⟨hεt, ht, hn, s, hs⟩ := hz
  have hq : 0 < PhysicalWaveSum.physicalQ SelectedPrimary.h (z.1, z.2) :=
    PhysicalWaveSum.physicalQ_pos hh hh1 (w := (z.1, z.2)) ht
  have hre : radialEnergy z.2 = 0 := by
    rw [hs]
    simp [radialEnergy, coordinateVector]
  have h1 := ((hcyl z.1 hεt ht z.2 hn).1 (Or.inl (by
    rw [hre]
    exact mul_pos (NominalConeAssembly.activeLeft_pos SelectedPrimary.nominal) hq))).1
  exact h1.trans (base_axis_selfSimilarOn SelectedPrimary.certificate SelectedPrimary.modulation
    SelectedPrimary.upper B ⟨ht, s, hs⟩)

end Fields

/-! ## Every viscosity -/

open SelectedCandidateConstruction in
/-- **The heat exterior at viscosity `ν`.** Named field: `u = NavierStokesR3.scheduleVelocity
ν a`, for a strictly increasing schedule `a` with `a₀ > 0`. There is `ε > 0`, the same for all
`ν`, such that for every real `ν`, at every point `(t, x)` whose rescaled point `(t, x / √ν)`
satisfies `1 - ε < t < 1`, `‖x / √ν‖ < ε` and `K q < r² / 2`, the velocity is
`(1 - t)^(-(1/2 + h)) • 𝓗_ν ((1 - t)^(-1/2) • x)` with `𝓗_ν y = √ν • 𝓗 (y / √ν)`. The
statement is about the flow for `ν > 0`; for `ν ≤ 0` the set is empty.

Why it matters: the exact piece in the heat exterior exists at every viscosity `ν > 0`, with
one `ε` for all `ν`.
Idea of the proof: `fields_exterior_selfSimilarOn` carried through the rescaling (10.22) by
`SelfSimilarOn.rescale`. -/
theorem scheduleVelocity_exterior_selfSimilarOn {a : ℕ → ℕ} (hmono : StrictMono a)
    (ha0 : 0 < a 0) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ ν : ℝ, SelfSimilarOn (scheduleVelocity ν a) (1 / 2 + SelectedPrimary.h)
      (1 / 2)
      (fun y ↦ Real.sqrt ν • heatProfile
        (BaseExterior.nominalHeatNormalization SelectedPrimary.nominal) SelectedPrimary.h
        ((Real.sqrt ν)⁻¹ • y))
      {z | 1 - ε < z.1 ∧ z.1 < 1 ∧ ‖(Real.sqrt ν)⁻¹ • z.2‖ < ε ∧
        AnalyticCore.swirlThreshold *
            PhysicalWaveSum.physicalQ SelectedPrimary.h (z.1, (Real.sqrt ν)⁻¹ • z.2) <
          radialEnergy ((Real.sqrt ν)⁻¹ • z.2)} := by
  obtain ⟨ε, hε, hu⟩ := fields_exterior_selfSimilarOn selectedBudget selectedThreshold_geometry
    hmono ha0
  exact ⟨ε, hε, fun ν ↦ hu.rescale (Real.sqrt ν) (Real.sqrt ν)⁻¹⟩

open SelectedCandidateConstruction in
/-- **The axis at viscosity `ν`.** Named field: `u = NavierStokesR3.scheduleVelocity ν a`, for
a strictly increasing schedule `a` with `a₀ > 0`. There is `ε > 0`, the same for all `ν`, such
that for every real `ν`, at every point `(t, x)` whose rescaled point `(t, x / √ν)` is a point
`(t, (0, 0, s))` of the axis with `1 - ε < t < 1` and `‖x / √ν‖ < ε`, the velocity is
`(1 - t)^(-(1/2 + h)) • U_ν ((1 - t)^(-(1/2 - h)) • x)` with `U_ν y = √ν • u_B (0, y / √ν)`.
The statement is about the flow for `ν > 0`; for `ν ≤ 0` the field and the profile are zero.

Why it matters: the exact piece on the axis exists at every viscosity `ν > 0`, with one `ε`
for all `ν`.
Idea of the proof: `fields_axis_selfSimilarOn` carried through the rescaling (10.22) by
`SelfSimilarOn.rescale`. -/
theorem scheduleVelocity_axis_selfSimilarOn {a : ℕ → ℕ} (hmono : StrictMono a) (ha0 : 0 < a 0) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ ν : ℝ, SelfSimilarOn (scheduleVelocity ν a) (1 / 2 + SelectedPrimary.h)
      (1 / 2 - SelectedPrimary.h)
      (fun y ↦ Real.sqrt ν • AnnularSlowBase.velocity SelectedPrimary.certificate
        SelectedPrimary.modulation SelectedPrimary.upper selectedBudget
        (0, (Real.sqrt ν)⁻¹ • y))
      {z | 1 - ε < z.1 ∧ z.1 < 1 ∧ ‖(Real.sqrt ν)⁻¹ • z.2‖ < ε ∧
        ∃ s : ℝ, (Real.sqrt ν)⁻¹ • z.2 = s • coordinateVector 2} := by
  obtain ⟨ε, hε, hu⟩ := fields_axis_selfSimilarOn selectedBudget selectedThreshold_geometry
    hmono ha0
  exact ⟨ε, hε, fun ν ↦ hu.rescale (Real.sqrt ν) (Real.sqrt ν)⁻¹⟩

/-! ## The zoom -/

/-- **The similarity variables at a zoomed point.** Let `0 < h < 1/2`, `R ≥ 0`, `η₀ < 1`,
`τ > 0` with `R τ^h ≤ η₀`, and `‖y‖ ≤ R`. At the point `(1 - τ, √τ • y)` the similarity scale
`q` satisfies `τ ≤ q ≤ τ / (1 - η₀²)` and the similarity angle satisfies `|η| ≤ η₀`. So in the
zoom at the length `√τ` the angle `η` is at most `R τ^h` on the ball `‖y‖ ≤ R`, once
`R τ^h < 1`; no lower bound is proved.

Why it matters: this is the source of the rate `τ^h` of the zoom limits of
`NavierStokes/SelfSimilar/BaseZoom.lean`, and it puts the zoomed points into the heat exterior
in `zoom_exterior`.
Idea of the proof: the zoomed point lies in a box with the widths `R √τ`, `R √τ` and
`η₀ τ^(1/2 - h)`, where `CriticalNorms.box_similarity` gives the three bounds. -/
theorem zoom_similarity {h : ℝ} (hh : 0 < h) (hh1 : h < 1 / 2) {R η₀ τ : ℝ} (hR : 0 ≤ R)
    (hη₀ : η₀ < 1) (hτ : 0 < τ) (hτR : R * τ ^ h ≤ η₀) {y : ℝ^3} (hy : ‖y‖ ≤ R) :
    τ ≤ PhysicalWaveSum.physicalQ h (1 - τ, τ ^ (1 / 2 : ℝ) • y) ∧
      PhysicalWaveSum.physicalQ h (1 - τ, τ ^ (1 / 2 : ℝ) • y) ≤ τ / (1 - η₀ ^ 2) ∧
      |SimilarityProfile.eta h (profilePoint (1 - τ) (τ ^ (1 / 2 : ℝ) • y))| ≤ η₀ := by
  have hsq : τ ^ (1 / 2 : ℝ) = Real.sqrt τ := (Real.sqrt_eq_rpow τ).symm
  have hxi : ∀ i : Fin 3, |(τ ^ (1 / 2 : ℝ) • y) i| ≤ R * Real.sqrt τ := fun i ↦ by
    have hyi : |y i| ≤ R := by
      have := (PiLp.norm_apply_le y i).trans hy
      rwa [Real.norm_eq_abs] at this
    rw [PiLp.smul_apply, smul_eq_mul, abs_mul, hsq, abs_of_nonneg (Real.sqrt_nonneg τ), mul_comm]
    exact mul_le_mul_of_nonneg_right hyi (Real.sqrt_nonneg τ)
  have hsplit : Real.sqrt τ = τ ^ h * τ ^ CoordinateAlgebra.D h := by
    rw [← hsq, ← Real.rpow_add hτ]
    congr 1
    unfold CoordinateAlgebra.D
    ring
  have hbox : τ ^ (1 / 2 : ℝ) • y ∈ CriticalNorms.box
      (CriticalNorms.widths (Real.sqrt (R ^ 2)) η₀ (CoordinateAlgebra.D h) (1 - (1 - τ))) := by
    rw [sub_sub_cancel, Real.sqrt_sq hR]
    intro i
    fin_cases i
    · exact hxi 0
    · exact hxi 1
    · refine (hxi 2).trans ?_
      change R * Real.sqrt τ ≤ η₀ * τ ^ CoordinateAlgebra.D h
      rw [hsplit, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right hτR (Real.rpow_nonneg hτ.le _)
  have hb := CriticalNorms.box_similarity hh hh1 (sq_nonneg R) hη₀ (t := 1 - τ) (by linarith)
    hbox
  rw [sub_sub_cancel] at hb
  exact ⟨hb.1, hb.2.1, hb.2.2.2⟩

/-- **The zoom and the parabolic zoom.** For every velocity field `u`, every real `h` and
`0 < τ ≤ 1`, the zoom with speed exponent `1/2 + h` and length exponent `1/2` is `τ^h` times the
parabolic zoom `NavierStokesR3.ParabolicScaling.velocity` (defined in
`NavierStokes/R3/Scaling/Parabolic/Definitions.lean`) at the scale `l = √τ` and the time `0`:

`τ^(1/2 + h) • u (1 - τ, √τ • y) = τ^h • (ParabolicScaling.velocity (√τ) u) (0, y)`.

Why it matters: the parabolic zoom `l u (1 + l² (t - 1), l x)` is the scaling of the
Navier–Stokes equations.
For the flow of the construction it has no bounded limit at the origin
(`NavierStokes.Experiments.Zoom.exists_zoom_origin`: its speed there is `l^(-2h) j` at time
`0`); the factor `τ^h = l^(2h)` is what makes the zoom of this file converge there.

Idea of the proof: unfold both sides; for `τ ≤ 1` the time `1 - τ` is not negative, so the
extension by zero of the parabolic zoom plays no role. -/
@[answers zoom : lemma]
theorem zoom_eq_parabolic (h : ℝ) (u : VelocityField) {τ : ℝ} (hτ : 0 < τ) (hτ1 : τ ≤ 1)
    (y : ℝ^3) :
    zoom (1 / 2 + h) (1 / 2) u τ y =
      τ ^ h • NavierStokesR3.ParabolicScaling.velocity (Real.sqrt τ) u (0, y) := by
  have hclock : NavierStokesR3.ParabolicScaling.clock (Real.sqrt τ) 0 = 1 - τ := by
    unfold NavierStokesR3.ParabolicScaling.clock
    rw [Real.sq_sqrt hτ.le]
    ring
  have hval : NavierStokesR3.ParabolicScaling.velocity (Real.sqrt τ) u (0, y) =
      Real.sqrt τ • u (1 - τ, Real.sqrt τ • y) := by
    change Real.sqrt τ • NavierStokesR3.ParabolicScaling.zeroBefore u
      (NavierStokesR3.ParabolicScaling.clock (Real.sqrt τ) 0, Real.sqrt τ • y) = _
    rw [hclock, NavierStokesR3.ParabolicScaling.zeroBefore_eq_of_nonneg u
      (z := (1 - τ, Real.sqrt τ • y)) (by simpa using hτ1)]
  rw [hval, zoom, smul_smul, Real.sqrt_eq_rpow, ← Real.rpow_add hτ, add_comm]

/-- **Where the zoom has a nonzero limit, the parabolic zoom is unbounded.** For every velocity
field `u`, every `h > 0` and every point `y`: if the zoom `τ^(1/2 + h) • u (1 - τ, √τ • y)`
tends to a nonzero vector as `τ ↓ 0`, then the norm of the parabolic zoom
`(ParabolicScaling.velocity (√τ) u) (0, y)`, which for `0 < τ ≤ 1` is `√τ • u (1 - τ, √τ • y)`,
tends to infinity.

Why it matters: a nonzero limit in the normalization with the larger amplitude `τ^(1/2 + h)`
makes the velocity in the normalization of the scaling of the equations diverge at that point
of the zoom. It is a statement at one point `y`. Idea of the proof: by `zoom_eq_parabolic` the
parabolic zoom is `τ^(-h)` times the zoom. -/
theorem tendsto_norm_parabolic_of_tendsto_zoom {h : ℝ} (hh : 0 < h) {u : VelocityField}
    {y w : ℝ^3} (hw : w ≠ 0)
    (hz : Tendsto (fun τ : ℝ ↦ zoom (1 / 2 + h) (1 / 2) u τ y) (𝓝[>] 0) (𝓝 w)) :
    Tendsto (fun τ : ℝ ↦ ‖NavierStokesR3.ParabolicScaling.velocity (Real.sqrt τ) u (0, y)‖)
      (𝓝[>] 0) atTop := by
  have hpow : Tendsto (fun τ : ℝ ↦ τ ^ (-h)) (𝓝[>] 0) atTop :=
    tendsto_rpow_neg_nhdsGT_zero (neg_lt_zero.2 hh)
  refine (hpow.atTop_mul_pos (norm_pos_iff.2 hw) hz.norm).congr' ?_
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iic_mem_nhds zero_lt_one)]
    with τ hτ hτ1
  rw [zoom_eq_parabolic h u hτ hτ1 y, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hτ.le _),
    ← mul_assoc, ← Real.rpow_add hτ, neg_add_cancel, Real.rpow_zero, one_mul]

section FieldsZoom

variable (B : ℕ) {N0 : ℕ} (hN : SelectedCarrierGeometry.geometricThreshold ≤ N0) {a : ℕ → ℕ}

/-- **The zoom does not move in the heat exterior.** Named field: the compact velocity
`u = StageWindow.velocity B N0 hN a`, for a strictly increasing schedule `a` with `a₀ > 0`. For
every `κ > K = AnalyticCore.swirlThreshold` and every real `R` there is `τ₀ > 0` such that for
`0 < τ < τ₀`,

`τ^(1/2 + h) • u (1 - τ, √τ • y) = 𝓗 y`

at every `y` with `‖y‖ ≤ R` and `(y₀² + y₁²) / 2 ≥ κ`, with `𝓗` the heat swirl of the profile at
time `0`. So on these sets the zoom at the length `√τ` and the speed `τ^(-(1/2 + h))` is
stationary at late times. `τ₀` is existential and depends on `κ`, `R` and the schedule.

Why it matters: in the outer part of the zoom window the picture is stationary from some time
on, not only convergent. Idea of the proof: for small `τ` the zoomed points lie in the heat
exterior (`zoom_similarity` bounds the similarity scale by `τ / (1 - η₀²)`), where the flow is
self-similar with the length exponent of the zoom (`SelfSimilarOn.zoom_eq`). The set of such
`y` is empty unless `R ≥ √(2 κ)`. -/
@[answers zoom : family]
theorem zoom_exterior (hmono : StrictMono a) (ha0 : 0 < a 0) {κ : ℝ}
    (hκ : AnalyticCore.swirlThreshold < κ) (R : ℝ) :
    ∃ τ₀ : ℝ, 0 < τ₀ ∧ ∀ τ : ℝ, 0 < τ → τ < τ₀ → ∀ y : ℝ^3, ‖y‖ ≤ R → κ ≤ radialEnergy y →
      zoom (1 / 2 + SelectedPrimary.h) (1 / 2) (StageWindow.velocity B N0 hN a) τ y =
        heatProfile (BaseExterior.nominalHeatNormalization SelectedPrimary.nominal)
          SelectedPrimary.h y := by
  have hh := SelectedPrimary.outgoing.data.h_pos
  have hh1 := SelectedPrimary.outgoing.data.h_lt_half
  have hK := AnalyticCore.swirlThreshold_pos
  have hκ0 : 0 < κ := hK.trans hκ
  obtain ⟨ε, hε, hu⟩ := fields_exterior_selfSimilarOn B hN hmono ha0
  -- the angle `η₀` with `η₀² = (1 - K/κ)/2`, and `R' = |R| + 1`
  set m : ℝ := (1 - AnalyticCore.swirlThreshold / κ) / 2 with hm
  have hKκ : AnalyticCore.swirlThreshold / κ < 1 := (div_lt_one hκ0).2 hκ
  have hm0 : 0 < m := by rw [hm]; linarith
  have hm1 : m < 1 / 2 := by
    rw [hm]
    have : 0 < AnalyticCore.swirlThreshold / κ := div_pos hK hκ0
    linarith
  set η₀ : ℝ := Real.sqrt m with hη₀
  have hη₀sq : η₀ ^ 2 = m := Real.sq_sqrt hm0.le
  have hη₀0 : 0 < η₀ := Real.sqrt_pos.2 hm0
  have hη₀1 : η₀ < 1 := by
    rw [hη₀, Real.sqrt_lt' one_pos]
    linarith
  set R' : ℝ := |R| + 1 with hR'
  have hR'0 : 0 < R' := by positivity
  -- the time threshold
  set τ₀ : ℝ := min (min ε ((ε / R') ^ 2)) ((η₀ / R') ^ (1 / SelectedPrimary.h)) with hτ₀
  have hτ₀0 : 0 < τ₀ := lt_min (lt_min hε (by positivity)) (Real.rpow_pos_of_pos (by positivity) _)
  refine ⟨τ₀, hτ₀0, fun τ hτ hττ₀ y hy hyκ ↦ ?_⟩
  have hτε : τ < ε := hττ₀.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hτR : τ < (ε / R') ^ 2 := hττ₀.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hτη : τ < (η₀ / R') ^ (1 / SelectedPrimary.h) := hττ₀.trans_le (min_le_right _ _)
  have hyR' : ‖y‖ ≤ R' := hy.trans ((le_abs_self R).trans (by linarith))
  have hsq : τ ^ (1 / 2 : ℝ) = Real.sqrt τ := (Real.sqrt_eq_rpow τ).symm
  have hsqrtτ : Real.sqrt τ < ε / R' := by
    rw [Real.sqrt_lt' (by positivity)]
    exact hτR
  have hτh : R' * τ ^ SelectedPrimary.h ≤ η₀ := by
    have h1 : τ ^ SelectedPrimary.h ≤ ((η₀ / R') ^ (1 / SelectedPrimary.h)) ^ SelectedPrimary.h :=
      Real.rpow_le_rpow hτ.le hτη.le hh.le
    rw [← Real.rpow_mul (by positivity), one_div, inv_mul_cancel₀ hh.ne', Real.rpow_one] at h1
    calc
      R' * τ ^ SelectedPrimary.h ≤ R' * (η₀ / R') := mul_le_mul_of_nonneg_left h1 hR'0.le
      _ = η₀ := by field_simp
  obtain ⟨-, hq, -⟩ := zoom_similarity hh hh1 hR'0.le hη₀1 hτ hτh hyR'
  have hmem : (1 - τ, τ ^ (1 / 2 : ℝ) • y) ∈ {z : ℝ × ℝ^3 | 1 - ε < z.1 ∧ z.1 < 1 ∧
      ‖z.2‖ < ε ∧ AnalyticCore.swirlThreshold * PhysicalWaveSum.physicalQ SelectedPrimary.h z <
        radialEnergy z.2} := by
    refine ⟨by linarith, by linarith, ?_, ?_⟩
    · change ‖τ ^ (1 / 2 : ℝ) • y‖ < ε
      rw [norm_smul, hsq, Real.norm_of_nonneg (Real.sqrt_nonneg τ)]
      calc
        Real.sqrt τ * ‖y‖ ≤ Real.sqrt τ * R' :=
          mul_le_mul_of_nonneg_left hyR' (Real.sqrt_nonneg τ)
        _ < ε / R' * R' := mul_lt_mul_of_pos_right hsqrtτ hR'0
        _ = ε := by field_simp
    · change AnalyticCore.swirlThreshold *
        PhysicalWaveSum.physicalQ SelectedPrimary.h (1 - τ, τ ^ (1 / 2 : ℝ) • y) <
          radialEnergy (τ ^ (1 / 2 : ℝ) • y)
      have hre : radialEnergy (τ ^ (1 / 2 : ℝ) • y) = τ * radialEnergy y := by
        rw [LeiRen.HeatExterior.radialEnergy_smul, hsq, Real.sq_sqrt hτ.le]
      have hden : 0 < 1 - η₀ ^ 2 := by rw [hη₀sq]; linarith
      have hKlt : AnalyticCore.swirlThreshold < κ * (1 - η₀ ^ 2) := by
        rw [hη₀sq, hm]
        have h2 : κ * (1 - (1 - AnalyticCore.swirlThreshold / κ) / 2) =
            (κ + AnalyticCore.swirlThreshold) / 2 := by
          field_simp
          ring
        rw [h2]
        linarith
      rw [hre]
      calc
        AnalyticCore.swirlThreshold *
            PhysicalWaveSum.physicalQ SelectedPrimary.h (1 - τ, τ ^ (1 / 2 : ℝ) • y)
            ≤ AnalyticCore.swirlThreshold * (τ / (1 - η₀ ^ 2)) :=
          mul_le_mul_of_nonneg_left hq hK.le
        _ = τ * (AnalyticCore.swirlThreshold / (1 - η₀ ^ 2)) := by ring
        _ < τ * κ := mul_lt_mul_of_pos_left ((div_lt_iff₀ hden).2 hKlt) hτ
        _ ≤ τ * radialEnergy y := mul_le_mul_of_nonneg_left hyκ hτ.le
  rw [hu.zoom_eq hτ (1 / 2) hmem, sub_self, Real.rpow_zero, one_smul]

/-- **The zoom on the axis reads the axial profile at `τ^h s`.** Named field: the compact
velocity `u = StageWindow.velocity B N0 hN a`, for a strictly increasing schedule `a` with
`a₀ > 0`. There is `ε > 0` such that for `0 < τ < ε` and every real `s` with `√τ |s| < ε`,

`τ^(1/2 + h) • u (1 - τ, (0, 0, √τ s)) = u_B (0, (0, 0, τ^h s))`,

with `u_B` the base velocity of the construction.

Why it matters: the zoom at the length `√τ` sees the axial profile, which lives at the longer
length `τ^(1/2 - h)`, through a window that closes like `τ^h`. Idea of the proof:
`SelfSimilarOn.zoom_eq` with the length exponents `1/2` of the zoom and `1/2 - h` of the axis. -/
theorem zoom_axis (hmono : StrictMono a) (ha0 : 0 < a 0) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ τ : ℝ, 0 < τ → τ < ε → ∀ s : ℝ, τ ^ (1 / 2 : ℝ) * |s| < ε →
      zoom (1 / 2 + SelectedPrimary.h) (1 / 2) (StageWindow.velocity B N0 hN a) τ
          (s • coordinateVector 2) =
        AnnularSlowBase.velocity SelectedPrimary.certificate SelectedPrimary.modulation
          SelectedPrimary.upper B (0, (τ ^ SelectedPrimary.h * s) • coordinateVector 2) := by
  obtain ⟨ε, hε, hu⟩ := fields_axis_selfSimilarOn B hN hmono ha0
  refine ⟨ε, hε, fun τ hτ hτε s hs ↦ ?_⟩
  have hen : ‖(coordinateVector 2 : ℝ^3)‖ = 1 := by simp [coordinateVector]
  have hmem : (1 - τ, τ ^ (1 / 2 : ℝ) • s • (coordinateVector 2 : ℝ^3)) ∈
      {z : ℝ × ℝ^3 | 1 - ε < z.1 ∧ z.1 < 1 ∧ ‖z.2‖ < ε ∧
        ∃ s : ℝ, z.2 = s • coordinateVector 2} := by
    refine ⟨by linarith, by linarith, ?_, τ ^ (1 / 2 : ℝ) * s, by rw [smul_smul]⟩
    change ‖τ ^ (1 / 2 : ℝ) • s • (coordinateVector 2 : ℝ^3)‖ < ε
    rwa [norm_smul, norm_smul, hen, mul_one, Real.norm_of_nonneg (Real.rpow_nonneg hτ.le _),
      Real.norm_eq_abs]
  have hexp : (1 / 2 : ℝ) - (1 / 2 - SelectedPrimary.h) = SelectedPrimary.h := by ring
  rw [hu.zoom_eq hτ (1 / 2) hmem, smul_smul, hexp]

/-- **The zoom on the axis converges.** Named field: the compact velocity
`u = StageWindow.velocity B N0 hN a`, for a strictly increasing schedule `a` with `a₀ > 0`. For
every real `s`, as `τ ↓ 0`,

`τ^(1/2 + h) • u (1 - τ, (0, 0, √τ s)) → j e_z`,

with `h = SelectedPrimary.h` and `j` the axis amplitude of the profile. The rate is in
`tendsto_zoom_axis_slope`.

Why it matters: on the axis the zoom has a limit, and the limit `j e_z` is not zero.
Idea of the proof: by `zoom_axis` the zoom is the axial profile at `τ^h s`, the profile is
continuous at `0`, and its value there is `j e_z` (`AnnularSlowBase.origin`). -/
theorem tendsto_zoom_axis (hmono : StrictMono a) (ha0 : 0 < a 0) (s : ℝ) :
    Tendsto (fun τ : ℝ ↦ zoom (1 / 2 + SelectedPrimary.h) (1 / 2)
        (StageWindow.velocity B N0 hN a) τ (s • coordinateVector 2))
      (𝓝[>] 0) (𝓝 (SelectedPrimary.nominal.axis.j • (coordinateVector 2 : ℝ^3))) := by
  have hh := SelectedPrimary.outgoing.data.h_pos
  obtain ⟨ε, hε, hz⟩ := zoom_axis B hN hmono ha0
  -- the axial profile at the time `0`: continuous at the origin, with the value `j e_z` there
  set f : ℝ → ℝ^3 := fun ζ ↦ AnnularSlowBase.velocity SelectedPrimary.certificate
    SelectedPrimary.modulation SelectedPrimary.upper B (0, ζ • coordinateVector 2) with hf
  have hcont : ContinuousAt f 0 :=
    (OriginStrain.hasDerivAt_velocity_axis SelectedPrimary.certificate
      SelectedPrimary.modulation SelectedPrimary.upper B (by norm_num : (0 : ℝ) < 1)).continuousAt
  have hf0 : f 0 = SelectedPrimary.nominal.axis.j • (coordinateVector 2 : ℝ^3) := by
    have h1 := AnnularSlowBase.origin SelectedPrimary.certificate SelectedPrimary.modulation
      SelectedPrimary.upper B (by norm_num : (0 : ℝ) < 1)
    simp only [hf, zero_smul]
    rw [h1]
    simp
  -- the window `τ^h s` tends to zero
  have hg : Tendsto (fun τ : ℝ ↦ τ ^ SelectedPrimary.h * s) (𝓝[>] 0) (𝓝 0) := by
    have hc : ContinuousAt (fun τ : ℝ ↦ τ ^ SelectedPrimary.h * s) 0 :=
      (Real.continuousAt_rpow_const 0 SelectedPrimary.h (Or.inr hh.le)).mul continuousAt_const
    have h0 : (0 : ℝ) ^ SelectedPrimary.h * s = 0 := by
      rw [Real.zero_rpow hh.ne', zero_mul]
    have := hc.tendsto
    rw [h0] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hlim : Tendsto (fun τ : ℝ ↦ f (τ ^ SelectedPrimary.h * s)) (𝓝[>] 0) (𝓝 (f 0)) :=
    hcont.tendsto.comp hg
  rw [hf0] at hlim
  refine hlim.congr' ?_
  -- for small `τ` the zoom is the axial profile at `τ^h s`
  have hsmall : ∀ᶠ τ : ℝ in 𝓝[>] 0, τ < ε ∧ τ ^ (1 / 2 : ℝ) * |s| < ε := by
    have hc : ContinuousAt (fun τ : ℝ ↦ τ ^ (1 / 2 : ℝ) * |s|) 0 :=
      (Real.continuousAt_rpow_const 0 (1 / 2) (Or.inr (by norm_num))).mul continuousAt_const
    have h0 : (0 : ℝ) ^ (1 / 2 : ℝ) * |s| < ε := by
      rw [Real.zero_rpow (by norm_num), zero_mul]
      exact hε
    exact nhdsWithin_le_nhds
      ((continuousAt_id.eventually_lt_const (by simpa using hε)).and
        (hc.eventually_lt_const h0))
  filter_upwards [hsmall, self_mem_nhdsWithin] with τ hτs hτ
  exact (hz τ hτ hτs.1 s hτs.2).symm

/-- **The limit of the zoom on the axis, and its rate.** Named field: the compact velocity
`u = StageWindow.velocity B N0 hN a`, for a strictly increasing schedule `a` with `a₀ > 0`. For
every real `s ≠ 0`, as `τ ↓ 0`,

`(τ^h s)⁻¹ • (τ^(1/2 + h) • u (1 - τ, (0, 0, √τ s)) - j e_z) → 4 e_z`,

with `h = SelectedPrimary.h` and `j` the axis amplitude of the profile. So for each fixed
`s ≠ 0` the zoom at `(0, 0, s)` is `j e_z + 4 τ^h s e_z + o(τ^h)`: it tends to `j e_z`, at the
rate `τ^h` and no faster. The statement is pointwise in `s`.

Why it matters: at each axis point with `s ≠ 0` it gives the rate of the zoom, and shows that the
rate `τ^h` cannot be improved there. With `zoomLimit_axis` of `ZoomLimit.lean` (the limit
profile on the axis is `j e_z`) it says that the rate `τ^h` of the zoom limit is attained on
the axis (`tendsto_zoom_sub_zoomLimit_slope`). Idea of the proof: `zoom_axis`, and the
derivative `4 e_z` of the axial profile at the origin
(`OriginStrain.hasDerivAt_velocity_axis` at the time `0`). -/
@[answers zoom : family]
theorem tendsto_zoom_axis_slope (hmono : StrictMono a) (ha0 : 0 < a 0) {s : ℝ} (hs : s ≠ 0) :
    Tendsto (fun τ : ℝ ↦ (τ ^ SelectedPrimary.h * s)⁻¹ •
        (zoom (1 / 2 + SelectedPrimary.h) (1 / 2) (StageWindow.velocity B N0 hN a) τ
            (s • coordinateVector 2) -
          SelectedPrimary.nominal.axis.j • (coordinateVector 2 : ℝ^3)))
      (𝓝[>] 0) (𝓝 ((4 : ℝ) • (coordinateVector 2 : ℝ^3))) := by
  have hh := SelectedPrimary.outgoing.data.h_pos
  obtain ⟨ε, hε, hz⟩ := zoom_axis B hN hmono ha0
  -- the axial profile and its derivative at the origin
  set f : ℝ → ℝ^3 := fun ζ ↦ AnnularSlowBase.velocity SelectedPrimary.certificate
    SelectedPrimary.modulation SelectedPrimary.upper B (0, ζ • coordinateVector 2) with hf
  have hder : HasDerivAt f ((4 : ℝ) • (coordinateVector 2 : ℝ^3)) 0 := by
    have h1 := OriginStrain.hasDerivAt_velocity_axis SelectedPrimary.certificate
      SelectedPrimary.modulation SelectedPrimary.upper B (by norm_num : (0 : ℝ) < 1)
    simpa using h1
  have hf0 : f 0 = SelectedPrimary.nominal.axis.j • (coordinateVector 2 : ℝ^3) := by
    have h1 := AnnularSlowBase.origin SelectedPrimary.certificate SelectedPrimary.modulation
      SelectedPrimary.upper B (by norm_num : (0 : ℝ) < 1)
    simp only [hf, zero_smul]
    rw [h1]
    simp
  have hslope := hasDerivAt_iff_tendsto_slope_zero.1 hder
  -- the window `τ^h s` tends to zero through nonzero values
  have hg : Tendsto (fun τ : ℝ ↦ τ ^ SelectedPrimary.h * s) (𝓝[>] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have hc : ContinuousAt (fun τ : ℝ ↦ τ ^ SelectedPrimary.h * s) 0 :=
        (Real.continuousAt_rpow_const 0 SelectedPrimary.h (Or.inr hh.le)).mul continuousAt_const
      have h0 : (0 : ℝ) ^ SelectedPrimary.h * s = 0 := by
        rw [Real.zero_rpow hh.ne', zero_mul]
      have := hc.tendsto
      rw [h0] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with τ hτ
      exact mul_ne_zero (Real.rpow_pos_of_pos hτ _).ne' hs
  have hcomp := hslope.comp hg
  refine hcomp.congr' ?_
  -- for small `τ` the zoom is the axial profile at `τ^h s`
  have hsmall : ∀ᶠ τ : ℝ in 𝓝[>] 0, τ < ε ∧ τ ^ (1 / 2 : ℝ) * |s| < ε := by
    have hc : ContinuousAt (fun τ : ℝ ↦ τ ^ (1 / 2 : ℝ) * |s|) 0 :=
      (Real.continuousAt_rpow_const 0 (1 / 2) (Or.inr (by norm_num))).mul continuousAt_const
    have h0 : (0 : ℝ) ^ (1 / 2 : ℝ) * |s| < ε := by
      rw [Real.zero_rpow (by norm_num), zero_mul]
      exact hε
    exact nhdsWithin_le_nhds
      ((continuousAt_id.eventually_lt_const (by simpa using hε)).and
        (hc.eventually_lt_const h0))
  filter_upwards [hsmall, self_mem_nhdsWithin] with τ hτs hτ
  simp only [Function.comp_apply, zero_add]
  rw [hz τ hτ hτs.1 s hτs.2, hf0]

/-- **The parabolic zoom of the flow of the construction is unbounded at the singular point.**
Named field: the compact velocity `u = StageWindow.velocity B N0 hN a`, for a strictly
increasing schedule `a` with `a₀ > 0`. With the scaling of the Navier–Stokes equations,
`u_l (t, x) = l u (1 + l² (t - 1), l x)`, at the scale `l = √τ`, the time `0` and the origin,

`‖(ParabolicScaling.velocity (√τ) u) (0, 0)‖ → ∞` as `τ ↓ 0`;

for `0 < τ ≤ 1` this norm is `‖√τ • u (1 - τ, 0)‖`.

Why it matters: at the origin the rate of the blowup is not the rate of the scaling of the
equations. The parabolic zoom diverges there, so it converges in no topology that gives a
finite limit at the origin; the zoom of this file is that zoom slowed by the factor `τ^h`.
Idea of the proof: `tendsto_norm_parabolic_of_tendsto_zoom` and the limit `j e_z ≠ 0`
of the zoom at the origin (`tendsto_zoom_axis`). -/
theorem tendsto_norm_parabolic_origin (hmono : StrictMono a) (ha0 : 0 < a 0) :
    Tendsto (fun τ : ℝ ↦ ‖NavierStokesR3.ParabolicScaling.velocity (Real.sqrt τ)
        (StageWindow.velocity B N0 hN a) (0, 0)‖) (𝓝[>] 0) atTop := by
  have hj := SelectedPrimary.nominal.axis.small.j_pos
  have hen : ‖(coordinateVector 2 : ℝ^3)‖ = 1 := by simp [coordinateVector]
  have hz := tendsto_zoom_axis B hN hmono ha0 0
  simp only [zero_smul] at hz
  refine tendsto_norm_parabolic_of_tendsto_zoom (h := SelectedPrimary.h)
    SelectedPrimary.outgoing.data.h_pos ?_ hz
  rw [← norm_ne_zero_iff, norm_smul, hen, mul_one, Real.norm_of_nonneg hj.le]
  exact hj.ne'

end FieldsZoom

open SelectedCandidateConstruction in
/-- **The parabolic zoom at a viscosity `ν > 0`.** Named field:
`u = NavierStokesR3.scheduleVelocity ν a`, for a strictly increasing schedule `a` with `a₀ > 0`
and every `ν > 0`: the norm of the parabolic zoom `(ParabolicScaling.velocity (√τ) u) (0, 0)`
at the scale `√τ`, the time `0` and the origin, which for `0 < τ ≤ 1` is `‖√τ • u (1 - τ, 0)‖`,
tends to infinity as `τ ↓ 0`.

Why it matters: at every viscosity the velocity at the origin grows faster than the rate
`(1 - t)^(-1/2)` of the scaling of the equations. Idea of the proof:
`tendsto_norm_parabolic_of_tendsto_zoom` and `tendsto_zoom_axis`, carried through the rescaling
(10.22) by `zoom_rescale`: the zoom at the origin tends to `√ν j e_z ≠ 0`. The statement is at
the origin only. -/
@[answers zoom : family]
theorem tendsto_norm_parabolic_scheduleVelocity {a : ℕ → ℕ} (hmono : StrictMono a)
    (ha0 : 0 < a 0) {ν : ℝ} (hν : 0 < ν) :
    Tendsto (fun τ : ℝ ↦ ‖NavierStokesR3.ParabolicScaling.velocity (Real.sqrt τ)
        (scheduleVelocity ν a) (0, 0)‖) (𝓝[>] 0) atTop := by
  have hj := SelectedPrimary.nominal.axis.small.j_pos
  have hs : 0 < Real.sqrt ν := Real.sqrt_pos.2 hν
  have hen : ‖(coordinateVector 2 : ℝ^3)‖ = 1 := by simp [coordinateVector]
  have hz := (tendsto_zoom_axis selectedBudget selectedThreshold_geometry hmono ha0 0).const_smul
    (Real.sqrt ν)
  simp only [zero_smul] at hz
  refine tendsto_norm_parabolic_of_tendsto_zoom (h := SelectedPrimary.h)
    SelectedPrimary.outgoing.data.h_pos ?_ (hz.congr fun τ ↦ ?_)
  · rw [← norm_ne_zero_iff, norm_smul, norm_smul, hen, mul_one, Real.norm_of_nonneg hs.le,
      Real.norm_of_nonneg hj.le]
    exact (mul_pos hs hj).ne'
  · have h1 : zoom (1 / 2 + SelectedPrimary.h) (1 / 2) (scheduleVelocity ν a) τ 0 =
        Real.sqrt ν • zoom (1 / 2 + SelectedPrimary.h) (1 / 2)
          (StageWindow.velocity selectedBudget selectedThreshold selectedThreshold_geometry a) τ
          ((Real.sqrt ν)⁻¹ • (0 : ℝ^3)) :=
      zoom_rescale _ _ _ (Real.sqrt ν) (Real.sqrt ν)⁻¹ τ 0
    rw [h1, smul_zero]

end NavierStokes.SelfSimilar
