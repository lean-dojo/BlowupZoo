/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
import NavierStokes.SelfSimilar.ProfileZoom
import Questions.NavierStokes

/-!
# The zoom limit of the base flow at the singular point

## Motivation

Question `zoom` (Hou's fifth question), thought experiment `zoom` of the site: what does the
base flow of the forced Navier–Stokes blowup look like at the length `√(1 - t)` and the speed
`(1 - t)^(-(1/2 + h))`, as `t ↑ 1`? This file proves that on the sets `‖y‖ ≤ R`,
`r_y²/2 ≤ X_max` it converges to a columnar profile, with the rate `(1 - t)^h`, for every base
flow of Section 5 of the paper.

## The idea

Each component of the base flow is a power of the similarity scale times a series whose first
coefficient is a smooth profile; the rest is smaller by a power of the scale. Under the zoom
the points of a bounded set approach the plane across the axis through the singular point, at
the rate `(1 - t)^h`. So the swirl and the axial velocity converge to their first coefficients
on that plane, and the radial velocity, which is of lower order, disappears.

In detail, write `τ = 1 - t`, `A = 1/2 + h`, `D = 1/2 - h`, and let `q`, `X = r² / (2 q)`, `η`
be the similarity variables (4.1) of a point `(t, x)`, with `r² / 2 = radialEnergy x`; on the
plane `x₂ = 0` one has `q = τ`. The axial component of
`u_B = AnnularSlowBase.velocity H v upper B` is `q^(-A)` times the cut series (5.34) of the
axial coefficients (`SlowBorelBase.baseVelocity_axial`). The first two components are
`u₀ = -x₀ (∂_z H / 2) - x₁ Ω` and `u₁ = -x₁ (∂_z H / 2) + x₀ Ω`, with `H` the stream factor and
`Ω = C₀⁻¹ q^(-A - 1/2) ·` (cut series of the swirl coefficients), `C₀ = W.axis.normalization`
(`baseVelocity_apply_zero`, `baseVelocity_apply_one`). So `u_B 2`, `C₀ Ω` and `H` are physical
profiles `q^b ·` (cut series), and `NavierStokes/SelfSimilar/ProfileZoom.lean` has the
estimates for one physical profile on a rectangle `0 ≤ X ≤ κ`; here `κ = X_max`. A cut series
differs from its coefficient of order zero by `O(q^(2h))` (`exists_physicalProfile_expansion`).
For `∂_z H` the chain rule with the derivatives `q_z`, `X_z`, `η_z` of Lemma 4.1 gives
`|∂_z H| ≤ C q⁻¹`: a derivative in `z` costs `q^(-D)` (`exists_partialZ_physicalProfile_le`).
So the swirl and the axial velocity are `q^(-A)` times profiles of `(X, η)`, up to corrections
of size at most `C q^(-A + 2h)`, and the radial velocity is at most `C q^(-1/2)`.

At the zoomed point `(1 - τ, √τ • y)` one has `τ = q (1 - η²)`, `X = Y (1 - η²)` with
`Y = r_y² / 2` (`inner_zoom` of `ProfileZoom.lean`) and `|η| ≤ R τ^h` (`zoom_similarity`). The
coefficients of order zero are smooth, so Lipschitz on the rectangle; this gives the rate
`τ^h` for the axial velocity and for the angular velocity (`exists_physicalProfile_zoom`).
`norm_smul_sub_le_of_components` joins the bounds for the radial part, the swirl and the axial
component into a bound for the vector. The limit
`V₀ (y) = f (Y, 0) (-y₁, y₀, 0) + U (Y, 0) e_z`, with `f` and `U` the swirl and axial profiles
of Theorem 4.6 on the plane `η = 0`, does not depend on `y₂`: a columnar field.

## Main results

The names are in the namespace `NavierStokes.SelfSimilar.BaseZoom`. A base flow is a flow of
Section 5 (every profile `F`, witness `W`, certificate `H`, modulation `v`, radius `upper` and
bound `B`), for `t < 1`, `q ≤ 1` and `0 ≤ X ≤ X_max`, the axis included, with
`X_max = AnnularSlowBase.boxRadius W upper = max upper X_b`.

* **general lemma** `baseVelocity_apply_zero`, `baseVelocity_apply_one`: for every strictly
  increasing schedule, `0 < h < 1/2`, smooth coefficients and `t < 1`, the summed base velocity
  `u = SlowBorelBase.baseVelocity a h C d` has `u₀ = -x₀ (∂_z H / 2) - x₁ Ω` and
  `u₁ = -x₁ (∂_z H / 2) + x₀ Ω`, with `H` its stream factor and
  `Ω = C⁻¹ q^(-A - 1/2) ·` (cut series of the swirl coefficients).
* **family** `exists_axial_expansion`: `|u_B 2 - q^(-A) U₀ (X, η)| ≤ C q^(-A + 2h)`.
* **family** `exists_swirl_expansion`:
  `|x₀ u_B 1 - x₁ u_B 0 - r² C₀⁻¹ q^(-A - 1/2) φ₀ (X, η)| ≤ C (r²/2) q^(-A - 1/2 + 2h)`, that is
  `u_θ = q^(-A) (E₀ (X, η) + O(q^(2h)))` with `E₀ = SlowBorelBase.leadingSwirl`.
* **family** `exists_radial_le`: `|x₀ u_B 0 + x₁ u_B 1| ≤ C (r²/2) q⁻¹`, that is
  `|u_r| ≤ C' q^(-1/2)`.
* **family** `exists_axial_zoom`, `exists_swirl_zoom`: the zoom limits of the axial component
  and of the swirl, with rate `τ^h`.
* **definition** `limitProfile`: the limit `V₀` of the zoom of a base flow.
* **family** `limitProfile_eq`, `limitProfile_zero_apply_two`: `V₀` in terms of the profile
  `(f, U)` of Theorem 4.6; `V₀ (0) 2 = j`, and `j > 0`, so it is not zero.
* **family** `exists_norm_zoom_sub_le`: for every base flow and every `R` there are
  `C, τ₀ > 0` with `‖τ^(1/2 + h) • u_B (1 - τ, √τ • y) - V₀ (y)‖ ≤ C τ^h` for `0 < τ ≤ τ₀`,
  `‖y‖ ≤ R`, `r_y² / 2 ≤ X_max`.
* **family** `tendsto_zoom`: the limit of the zoom at every `y` with `r_y² / 2 ≤ X_max`.
* **family** `exists_norm_sub_field_le`: for every `R` there are `C, τ₀ > 0` with
  `‖u_B (t, x) - field (1/2 + h) (1/2) V₀ (t, x)‖ ≤ C (1 - t)^(-1/2)` for `1 - τ₀ ≤ t < 1`,
  `‖x‖ ≤ R √(1 - t)`, `r²/2 ≤ X_max (1 - t)`; times `(1 - t)^(1/2 + h)` this is `C (1 - t)^h`.
* **family** `exists_norm_zoom_fields_core`, `exists_norm_zoom_fields_collar`: for the named
  velocity `StageWindow.velocity B N0 hN a` at viscosity one, with every strictly increasing
  schedule `a` with `a₀ > 0`: the same limit for `r_y² / 2 < X_a` and for
  `X_b < κ ≤ r_y² / 2 ≤ 2 X_b`, with `[X_a, X_b]` the active cone.

## Relations

* Uses `SlowBorelBase.baseVelocity_axial`, `AnnularSlowBase.scales_admissible`, `zoom` of this
  folder, and `LeiRen.HeatExterior.exists_fields_cylinder` (the velocity is the base velocity
  off the active cone).
* Uses `NavierStokes/SelfSimilar/ProfileZoom.lean` (module
  `NavierStokes.SelfSimilar.ProfileZoom`), which has the estimates for one physical profile
  and which this file continues. `exists_axial_expansion` and `exists_swirl_expansion` use its
  `exists_physicalProfile_expansion`, for the axial and for the swirl coefficients;
  `exists_axial_zoom` uses its `exists_physicalProfile_zoom`; `exists_radial_le` uses its
  `exists_partialZ_physicalProfile_le` for the stream factor, and `inner_mem_innerBox`;
  `exists_norm_zoom_sub_le` uses its `exists_physicalProfile_zoom`,
  `exists_partialZ_physicalProfile_le`, `inner_mem_innerBox`, `exists_zoom_scale` and
  `norm_smul_sub_le_of_components`; `exists_norm_zoom_fields_core` uses `exists_zoom_scale`,
  and `exists_norm_zoom_fields_collar` uses `exists_lt_radialEnergy_zoom`. That file uses
  `SlowBorelBase.normalized_correction_bound`,
  `SimilarityCoordinates.tau_coordinate_identity`, `ForceClass.norm_le_abs_add` and
  `zoom_similarity` of this folder.
* Extends `CriticalNorms.exists_base_axial_ge` (a lower bound for the axial velocity near the
  axis) to expansions of the axial velocity and of the swirl and an upper bound for the radial
  velocity on `0 ≤ X ≤ X_max`, and the growth
  (3.6) of the paper (`BaseAngularGrowth.normalized_velocity_ray_bound`: the swirl on one
  ray) to a bounded set of `y`.
* `exists_norm_zoom_sub_le` joins the axial limit, the limit of the angular velocity and the
  bound for the radial velocity; `exists_swirl_zoom` and `exists_norm_sub_field_le` are its
  corollaries; `tendsto_zoom` is its consequence at one point
  (`tendsto_of_norm_sub_le_rpow`); the statements for the construction are the statements for
  the base flow where the two velocities agree.
* Supporting lemma: `boxRadius_pos` (the radius `X_max` of the profile rectangle of a base flow
  is positive).
* Used by `NavierStokes/SelfSimilar/AnisotropicZoom.lean` and by
  `NavierStokes/SelfSimilar/ZoomLimit.lean`, which joins the two statements for the
  construction with `zoom_exterior` into the zoom limit off the active annulus.

## What stays open

* The compact velocity of the construction is the base velocity only off the active cone; in
  the cone `X_a ≤ X ≤ X_b` it contains the waves, and nothing is proved about its zoom there.
* The expansions hold for `X ≤ X_max`, where the cutoff schedule of the base flow is
  admissible (for the base flow of the construction `X_max = 2 X_b`).
* The rate `τ^h` is not claimed to be sharp off the axis. No derivative of the zoom is shown
  to converge, and nothing is said about the pressure or the vorticity. For the radial
  velocity only the bound is proved, no leading term. No equation for `V₀` is proved. All
  constants `C`, `τ₀` are existential. The statements for the compact velocity are at
  viscosity one (for a viscosity see `ZoomLimit.lean`).

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  The similarity variables (4.1) and Lemma 4.1; Theorem 4.6: the leading profile; Section 5:
  the cut series (5.34) and the comparison (5.42) of Proposition 5.5.
-/

noncomputable section

open Set Filter
open scoped Topology ContDiff

namespace NavierStokes.SelfSimilar.BaseZoom

open ProblemStatement AxisymmetricFields

/-! ## The Cartesian components of the summed base velocity -/

section Components

variable {a : ℕ → ℕ} {h : ℝ} {d : SlowBorelBase.Coefficients}

/-- Before the singular time the stream factor and the swirl potential of the summed base are
differentiable at every profile point. -/
private theorem differentiableAt_potentials (ha : StrictMono a) (hh : 0 < h) (hh1 : h < 1 / 2)
    (hd : SlowBorelBase.SmoothCoefficients d) (C : ℝ) {p : SlowBorelBase.Chart}
    (hp : p.1 < 1) :
    DifferentiableAt ℝ (SlowBorelBase.streamFactor a h C d) p ∧
      DifferentiableAt ℝ (SlowBorelBase.swirlPotential a h C d) p :=
  ⟨(SlowBorelBase.physicalProfile_smoothAt ha hh hh1
      (SlowBorelBase.bundleComponent_smooth hd C 0) (-CoordinateAlgebra.A h)
      hp).differentiableAt (by simp),
    (SlowBorelBase.physicalProfile_smoothAt ha hh hh1
      (SlowBorelBase.bundleComponent_smooth hd C 1) (1 / 2 - CoordinateAlgebra.A h)
      hp).differentiableAt (by simp)⟩

/-- **The first component of the summed base velocity.** For a strictly increasing schedule,
`0 < h < 1/2`, smooth coefficients and `t < 1`,

`u_B (t, x) 0 = -x₀ (∂_z H / 2) - x₁ Ω`,

where `H` is the stream factor at the profile point of `(t, x)` and
`Ω = C⁻¹ q^(-A - 1/2) · (cut series of the swirl coefficients)` is the angular velocity
(`u_θ = r Ω`), with `A = 1/2 + h` and `C` the normalization of the swirl potential. -/
theorem baseVelocity_apply_zero (ha : StrictMono a) (hh : 0 < h) (hh1 : h < 1 / 2)
    (hd : SlowBorelBase.SmoothCoefficients d) (C : ℝ) {t : ℝ} (ht : t < 1) (x : ℝ^3) :
    SlowBorelBase.baseVelocity a h C d (t, x) 0 =
      -(x 0 * (partialZ (SlowBorelBase.streamFactor a h C d) (profilePoint t x) / 2)) -
        x 1 * (C⁻¹ * SlowBorelBase.physicalProfile a h (-CoordinateAlgebra.A h - 1 / 2) d.phi
          (profilePoint t x)) := by
  obtain ⟨hH, hK⟩ := differentiableAt_potentials ha hh hh1 hd C (p := profilePoint t x) ht
  rw [SlowBorelBase.baseVelocity, AxisymmetricFields.velocity_zero _ _ _ _ hH hK,
    SlowBorelBase.partialS_swirlPotential ha hh hh1 hd C ht]
  ring

/-- **The second component of the summed base velocity.** For a strictly increasing schedule,
`0 < h < 1/2`, smooth coefficients and `t < 1`,

`u_B (t, x) 1 = -x₁ (∂_z H / 2) + x₀ Ω`,

with `H` and `Ω` as in `baseVelocity_apply_zero`. -/
theorem baseVelocity_apply_one (ha : StrictMono a) (hh : 0 < h) (hh1 : h < 1 / 2)
    (hd : SlowBorelBase.SmoothCoefficients d) (C : ℝ) {t : ℝ} (ht : t < 1) (x : ℝ^3) :
    SlowBorelBase.baseVelocity a h C d (t, x) 1 =
      -(x 1 * (partialZ (SlowBorelBase.streamFactor a h C d) (profilePoint t x) / 2)) +
        x 0 * (C⁻¹ * SlowBorelBase.physicalProfile a h (-CoordinateAlgebra.A h - 1 / 2) d.phi
          (profilePoint t x)) := by
  obtain ⟨hH, hK⟩ := differentiableAt_potentials ha hh hh1 hd C (p := profilePoint t x) ht
  rw [SlowBorelBase.baseVelocity, AxisymmetricFields.velocity_one _ _ _ _ hH hK,
    SlowBorelBase.partialS_swirlPotential ha hh hh1 hd C ht]
  ring

end Components

/-! ## The base flow in the similarity variables -/

section Base

variable {F : OutgoingProfile.Profile} {W : NominalProfile.Witness F}
  (H : NominalConeAssembly.Certificate W) {ld : ModulatedProfileAssembly.LoopData W}
  (v : ModulatedProfileAssembly.Witness ld)

/-- The radius of the profile rectangle of a base flow is positive. -/
theorem boxRadius_pos (upper : ℝ) : 0 < AnnularSlowBase.boxRadius W upper :=
  lt_of_lt_of_le (LeadingStressWeights.activeRight_pos W) (le_max_right upper _)

/-- **The axial velocity of the base flow, to leading order.** For every base flow of Section 5
there is `C > 0` such that at every point `(t, x)` with `t < 1`, similarity scale `q ≤ 1` and
`r²/2 ≤ X_max q`, where `X_max = AnnularSlowBase.boxRadius W upper`,

`|u_B (t, x) 2 - q^(-A) U₀ (X, η)| ≤ C q^(-A + 2h)`.

Here `A = 1/2 + h`, `(X, η)` is the similarity point of `(t, x)` and
`U₀ = (AnnularSlowBase.coefficients H v).axial 0` is the axial coefficient of order zero. -/
theorem exists_axial_expansion (upper : ℝ) (B : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, t < 1 → ∀ x : ℝ^3,
      PhysicalWaveSum.physicalQ F.data.h (t, x) ≤ 1 →
      radialEnergy x ≤
        AnnularSlowBase.boxRadius W upper * PhysicalWaveSum.physicalQ F.data.h (t, x) →
      |AnnularSlowBase.velocity H v upper B (t, x) 2 -
          PhysicalWaveSum.physicalQ F.data.h (t, x) ^ (-CoordinateAlgebra.A F.data.h) *
            (AnnularSlowBase.coefficients H v).axial 0
              (SimilarityProfile.inner F.data.h (profilePoint t x))| ≤
        C * PhysicalWaveSum.physicalQ F.data.h (t, x) ^
          (-CoordinateAlgebra.A F.data.h + 2 * F.data.h) := by
  have hh := F.data.h_pos
  have hh1 := F.data.h_lt_half
  have hd := AnnularSlowBase.coefficients_smooth H v
  have hax : SlowBorelBase.AdmissibleScales F.data.h (AnnularSlowBase.coefficients H v).axial
      (SlowBorelBase.innerBox 0 (AnnularSlowBase.boxRadius W upper))
      (AnnularSlowBase.scales H v upper B) :=
    SlowBorelBase.admissible_component hd (AnnularSlowBase.scales_admissible H v upper B) 5
  obtain ⟨C, hC, hCb⟩ := exists_physicalProfile_expansion hh hh1 hd.axial hax
  refine ⟨C, hC, fun t ht x hq1 hrad ↦ ?_⟩
  have hvel : AnnularSlowBase.velocity H v upper B (t, x) 2 =
      SlowBorelBase.physicalProfile (AnnularSlowBase.scales H v upper B) F.data.h
        (-CoordinateAlgebra.A F.data.h) (AnnularSlowBase.coefficients H v).axial
        (profilePoint t x) :=
    SlowBorelBase.baseVelocity_axial (AnnularSlowBase.scales_strictMono H v upper B) hh hh1 hd
      W.axis.normalization ht x
  rw [hvel]
  exact hCb _ t ht x hq1 hrad

/-- **The zoom limit of the axial velocity of the base flow.** For every base flow of Section 5
and every `R` there are `C, τ₀ > 0` such that for `0 < τ ≤ τ₀` and every `y ∈ ℝ³` with `‖y‖ ≤ R`
and `r_y²/2 ≤ X_max`, where `X_max = AnnularSlowBase.boxRadius W upper`, the axial component of
the zoom `τ^(1/2 + h) • u_B (1 - τ, √τ • y)` satisfies

`|τ^(1/2 + h) u_B (1 - τ, √τ • y) 2 - U₀ (r_y²/2, 0)| ≤ C τ^h`,

with `U₀ = (AnnularSlowBase.coefficients H v).axial 0`. -/
theorem exists_axial_zoom (upper : ℝ) (B : ℕ) (R : ℝ) :
    ∃ C τ₀ : ℝ, 0 < C ∧ 0 < τ₀ ∧ ∀ τ : ℝ, 0 < τ → τ ≤ τ₀ → ∀ y : ℝ^3, ‖y‖ ≤ R →
      radialEnergy y ≤ AnnularSlowBase.boxRadius W upper →
      |zoom (1 / 2 + F.data.h) (1 / 2) (AnnularSlowBase.velocity H v upper B) τ y 2 -
        (AnnularSlowBase.coefficients H v).axial 0 (radialEnergy y, 0)| ≤
        C * τ ^ F.data.h := by
  have hh := F.data.h_pos
  have hh1 := F.data.h_lt_half
  have hd := AnnularSlowBase.coefficients_smooth H v
  have hax : SlowBorelBase.AdmissibleScales F.data.h (AnnularSlowBase.coefficients H v).axial
      (SlowBorelBase.innerBox 0 (AnnularSlowBase.boxRadius W upper))
      (AnnularSlowBase.scales H v upper B) :=
    SlowBorelBase.admissible_component hd (AnnularSlowBase.scales_admissible H v upper B) 5
  obtain ⟨C, τ₀, hC, hτ₀, -, hb⟩ := exists_physicalProfile_zoom hh hh1
    (boxRadius_pos upper).le hd.axial hax (b := 1 / 2 + F.data.h)
    (by linarith) (by linarith) R
  refine ⟨C, τ₀, hC, hτ₀, fun τ hτ hττ₀ y hy hY ↦ ?_⟩
  have hvel : AnnularSlowBase.velocity H v upper B (1 - τ, τ ^ (1 / 2 : ℝ) • y) 2 =
      SlowBorelBase.physicalProfile (AnnularSlowBase.scales H v upper B) F.data.h
        (-(1 / 2 + F.data.h)) (AnnularSlowBase.coefficients H v).axial
        (profilePoint (1 - τ) (τ ^ (1 / 2 : ℝ) • y)) :=
    SlowBorelBase.baseVelocity_axial (AnnularSlowBase.scales_strictMono H v upper B) hh hh1 hd
      W.axis.normalization (by linarith) (τ ^ (1 / 2 : ℝ) • y)
  rw [zoom, PiLp.smul_apply, smul_eq_mul, hvel]
  exact hb τ hτ hττ₀ y hy hY

/-- **The swirl of the base flow, to leading order.** For every base flow of Section 5 there is
`C > 0` such that at every point `(t, x)` with `t < 1`, similarity scale `q ≤ 1` and
`r²/2 ≤ X_max q`, where `X_max = AnnularSlowBase.boxRadius W upper`,

`|x₀ u_B (t, x) 1 - x₁ u_B (t, x) 0 - r² C₀⁻¹ q^(-A - 1/2) φ₀ (X, η)| ≤ C (r²/2) q^(-A - 1/2 + 2h)`.

Here `x₀ u₁ - x₁ u₀ = r u_θ`, `A = 1/2 + h`, `C₀ = W.axis.normalization`, `(X, η)` is the
similarity point and `φ₀ = (AnnularSlowBase.coefficients H v).phi 0`. With
`r² q^(-1/2) = r √(2X)` this reads `u_θ = q^(-A) (E₀ (X, η) + O(q^(2h)))` where `r > 0`, with
`E₀ = √(2X) C₀⁻¹ φ₀ = SlowBorelBase.leadingSwirl`. -/
theorem exists_swirl_expansion (upper : ℝ) (B : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, t < 1 → ∀ x : ℝ^3,
      PhysicalWaveSum.physicalQ F.data.h (t, x) ≤ 1 →
      radialEnergy x ≤
        AnnularSlowBase.boxRadius W upper * PhysicalWaveSum.physicalQ F.data.h (t, x) →
      |x 0 * AnnularSlowBase.velocity H v upper B (t, x) 1 -
          x 1 * AnnularSlowBase.velocity H v upper B (t, x) 0 -
          2 * radialEnergy x * (W.axis.normalization⁻¹ *
            (PhysicalWaveSum.physicalQ F.data.h (t, x) ^
                (-CoordinateAlgebra.A F.data.h - 1 / 2) *
              (AnnularSlowBase.coefficients H v).phi 0
                (SimilarityProfile.inner F.data.h (profilePoint t x))))| ≤
        C * radialEnergy x * PhysicalWaveSum.physicalQ F.data.h (t, x) ^
          (-CoordinateAlgebra.A F.data.h - 1 / 2 + 2 * F.data.h) := by
  have hh := F.data.h_pos
  have hh1 := F.data.h_lt_half
  have hd := AnnularSlowBase.coefficients_smooth H v
  have hC₀ : 0 < W.axis.normalization⁻¹ := inv_pos.2 W.axis.normalization_pos
  have hmono := AnnularSlowBase.scales_strictMono H v upper B
  have hphi : SlowBorelBase.AdmissibleScales F.data.h (AnnularSlowBase.coefficients H v).phi
      (SlowBorelBase.innerBox 0 (AnnularSlowBase.boxRadius W upper))
      (AnnularSlowBase.scales H v upper B) :=
    SlowBorelBase.admissible_component hd (AnnularSlowBase.scales_admissible H v upper B) 6
  obtain ⟨C, hC, hCb⟩ := exists_physicalProfile_expansion hh hh1 hd.phi hphi
  refine ⟨2 * W.axis.normalization⁻¹ * C, mul_pos (mul_pos two_pos hC₀) hC,
    fun t ht x hq1 hrad ↦ ?_⟩
  have h0 : AnnularSlowBase.velocity H v upper B (t, x) 0 = _ :=
    baseVelocity_apply_zero hmono hh hh1 hd W.axis.normalization ht x
  have h1 : AnnularSlowBase.velocity H v upper B (t, x) 1 = _ :=
    baseVelocity_apply_one hmono hh hh1 hd W.axis.normalization ht x
  have hb := hCb (-CoordinateAlgebra.A F.data.h - 1 / 2) t ht x hq1 hrad
  have hs : 0 ≤ 2 * radialEnergy x * W.axis.normalization⁻¹ :=
    mul_nonneg (mul_nonneg zero_le_two (radialEnergy_nonneg x)) hC₀.le
  have hid : x 0 * AnnularSlowBase.velocity H v upper B (t, x) 1 -
      x 1 * AnnularSlowBase.velocity H v upper B (t, x) 0 -
      2 * radialEnergy x * (W.axis.normalization⁻¹ *
        (PhysicalWaveSum.physicalQ F.data.h (t, x) ^ (-CoordinateAlgebra.A F.data.h - 1 / 2) *
          (AnnularSlowBase.coefficients H v).phi 0
            (SimilarityProfile.inner F.data.h (profilePoint t x)))) =
      2 * radialEnergy x * W.axis.normalization⁻¹ *
        (SlowBorelBase.physicalProfile (AnnularSlowBase.scales H v upper B) F.data.h
            (-CoordinateAlgebra.A F.data.h - 1 / 2) (AnnularSlowBase.coefficients H v).phi
            (profilePoint t x) -
          PhysicalWaveSum.physicalQ F.data.h (t, x) ^ (-CoordinateAlgebra.A F.data.h - 1 / 2) *
            (AnnularSlowBase.coefficients H v).phi 0
              (SimilarityProfile.inner F.data.h (profilePoint t x))) := by
    rw [h0, h1]
    unfold radialEnergy
    ring
  rw [hid, abs_mul, abs_of_nonneg hs]
  refine (mul_le_mul_of_nonneg_left hb hs).trans_eq ?_
  ring

/-- **The radial velocity of the base flow is of lower order.** For every base flow of
Section 5 there is `C > 0` such that at every point `(t, x)` with `t < 1`, similarity scale
`q ≤ 1` and `r²/2 ≤ X_max q`, where `X_max = AnnularSlowBase.boxRadius W upper`,

`|x₀ u_B (t, x) 0 + x₁ u_B (t, x) 1| ≤ C (r²/2) q⁻¹`.

Here `x₀ u₀ + x₁ u₁ = r u_r`, so `|u_r| ≤ (C/2) r q⁻¹ = C √(X/2) q^(-1/2)` where `r > 0`: the
radial speed is smaller than the swirl and the axial speed, of order `q^(-1/2 - h)`, by the
factor `q^h`. No leading term is given. -/
theorem exists_radial_le (upper : ℝ) (B : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, t < 1 → ∀ x : ℝ^3,
      PhysicalWaveSum.physicalQ F.data.h (t, x) ≤ 1 →
      radialEnergy x ≤
        AnnularSlowBase.boxRadius W upper * PhysicalWaveSum.physicalQ F.data.h (t, x) →
      |x 0 * AnnularSlowBase.velocity H v upper B (t, x) 0 +
          x 1 * AnnularSlowBase.velocity H v upper B (t, x) 1| ≤
        C * radialEnergy x * (PhysicalWaveSum.physicalQ F.data.h (t, x))⁻¹ := by
  have hh := F.data.h_pos
  have hh1 := F.data.h_lt_half
  have hd := AnnularSlowBase.coefficients_smooth H v
  have hmono := AnnularSlowBase.scales_strictMono H v upper B
  obtain ⟨Cr, hCr, hrad⟩ := exists_partialZ_physicalProfile_le hh hh1
    (boxRadius_pos upper).le (SlowBorelBase.bundleComponent_smooth hd W.axis.normalization 0)
    (SlowBorelBase.admissible_component hd (AnnularSlowBase.scales_admissible H v upper B) 0)
    (-CoordinateAlgebra.A F.data.h)
  refine ⟨Cr, hCr, fun t ht x hq1 hradx ↦ ?_⟩
  have hZ : |partialZ (SlowBorelBase.streamFactor (AnnularSlowBase.scales H v upper B) F.data.h
      W.axis.normalization (AnnularSlowBase.coefficients H v)) (profilePoint t x)| ≤
      Cr * PhysicalWaveSum.physicalQ F.data.h (t, x) ^
        (-CoordinateAlgebra.A F.data.h - CoordinateAlgebra.D F.data.h) :=
    hrad (profilePoint t x) ht hq1 (inner_mem_innerBox hh hh1 ht hradx)
  have hexp : -CoordinateAlgebra.A F.data.h - CoordinateAlgebra.D F.data.h = -1 := by
    unfold CoordinateAlgebra.A CoordinateAlgebra.D
    ring
  rw [hexp, Real.rpow_neg_one] at hZ
  have h0 : AnnularSlowBase.velocity H v upper B (t, x) 0 = _ :=
    baseVelocity_apply_zero hmono hh hh1 hd W.axis.normalization ht x
  have h1 : AnnularSlowBase.velocity H v upper B (t, x) 1 = _ :=
    baseVelocity_apply_one hmono hh hh1 hd W.axis.normalization ht x
  have hid : x 0 * AnnularSlowBase.velocity H v upper B (t, x) 0 +
      x 1 * AnnularSlowBase.velocity H v upper B (t, x) 1 =
      -(radialEnergy x * partialZ (SlowBorelBase.streamFactor
        (AnnularSlowBase.scales H v upper B) F.data.h W.axis.normalization
        (AnnularSlowBase.coefficients H v)) (profilePoint t x)) := by
    rw [h0, h1]
    unfold radialEnergy
    ring
  rw [hid, abs_neg, abs_mul, abs_of_nonneg (radialEnergy_nonneg x)]
  refine (mul_le_mul_of_nonneg_left hZ (radialEnergy_nonneg x)).trans_eq ?_
  ring

/-- **The limit of the zoom of the base flow.** The columnar field

`V₀ (y) = Ω₀ (r_y²/2) (-y₁, y₀, 0) + U₀ (r_y²/2, 0) e_z`, `Ω₀ (Y) = C₀⁻¹ φ₀ (Y, 0)`,

with `r_y²/2 = radialEnergy y`, `C₀ = W.axis.normalization` and `φ₀`, `U₀` the swirl and axial
coefficients of order zero of `AnnularSlowBase.coefficients H v`. It does not depend on `y₂`.
Its swirl speed is `r_y Ω₀ = E₀ (r_y²/2, 0)` with `E₀ = SlowBorelBase.leadingSwirl`, and in terms
of the profile of Theorem 4.6 it is `limitProfile_eq`. -/
def limitProfile (y : ℝ^3) : ℝ^3 :=
  AxisymmetricResidual.pack
    (-(W.axis.normalization⁻¹ * (AnnularSlowBase.coefficients H v).phi 0 (radialEnergy y, 0) *
      y 1))
    (W.axis.normalization⁻¹ * (AnnularSlowBase.coefficients H v).phi 0 (radialEnergy y, 0) * y 0)
    ((AnnularSlowBase.coefficients H v).axial 0 (radialEnergy y, 0))

/-- **The limit profile is the profile of Theorem 4.6 on the plane `η = 0`.** For every `y`,
`V₀ (y) = f (r_y²/2, 0) (-y₁, y₀, 0) + U (r_y²/2, 0) e_z`, with `f = v.profiles.f` and
`U = v.profiles.U` the swirl and axial profiles of the modulated profile. -/
theorem limitProfile_eq (y : ℝ^3) :
    limitProfile H v y = AxisymmetricResidual.pack (-(v.profiles.f (radialEnergy y, 0) * y 1))
      (v.profiles.f (radialEnergy y, 0) * y 0) (v.profiles.U (radialEnergy y, 0)) := by
  have hz := EntranceAlignedBase.modulated_zero_fields H v (p := (radialEnergy y, 0))
    (radialEnergy_nonneg y) (by norm_num)
  have hφ : (AnnularSlowBase.coefficients H v).phi 0 (radialEnergy y, 0) =
      W.axis.normalization * v.profiles.f (radialEnergy y, 0) := hz.1
  have hU : (AnnularSlowBase.coefficients H v).axial 0 (radialEnergy y, 0) =
      v.profiles.U (radialEnergy y, 0) := hz.2.1
  rw [limitProfile, hφ, hU, ← mul_assoc, inv_mul_cancel₀ W.axis.normalization_pos.ne', one_mul]

/-- **The axial component of the limit profile at the origin is `j`**, the axis amplitude
`W.axis.j` of the profile. With `j > 0` (`W.axis.small.j_pos`) the profile is not zero. -/
theorem limitProfile_zero_apply_two : limitProfile H v 0 2 = W.axis.j := by
  have h0 : radialEnergy (0 : ℝ^3) = 0 := by simp [radialEnergy]
  have h1 := EntranceAlignedBase.modulated_leading_axis H v (eta := 0)
    ⟨by norm_num, by norm_num⟩
  simp only [mul_zero, zero_add] at h1
  rw [limitProfile, AxisymmetricResidual.pack_two, h0]
  exact h1

/-- **The zoom limit of the base flow.** For every base flow of Section 5 and every `R` there
are `C, τ₀ > 0` such that for `0 < τ ≤ τ₀` and every `y ∈ ℝ³` with `‖y‖ ≤ R` and
`r_y²/2 ≤ X_max`, where `X_max = AnnularSlowBase.boxRadius W upper`,

`‖τ^(1/2 + h) • u_B (1 - τ, √τ • y) - V₀ (y)‖ ≤ C τ^h`,

with `V₀ = limitProfile H v`, which does not depend on `y₂` and is not zero (`limitProfile_eq`,
`limitProfile_zero_apply_two`). The left side is the zoom `zoom (1/2 + h) (1/2) u_B τ y`. The
constants `C`, `τ₀` are existential and depend on `R` and the base flow. The rate `τ^h` is the
rate of the similarity angle `|η| ≤ R τ^h` and of the radial velocity; it is not claimed to be
sharp off the axis. For `R² / 2 ≤ X_max` the condition on `r_y²/2` follows from `‖y‖ ≤ R`
(`LeiRen.HeatExterior.norm_sq_eq_radialEnergy`).

Why it matters: it is the zoom limit of the leading part of the flow, up to the axis. Idea of
the proof: at the zoomed point `τ ≤ q ≤ 2 τ` and `|η| ≤ R τ^h` (`exists_zoom_scale`), each
coefficient profile is within `C τ^h` of its value at `η = 0` (`exists_physicalProfile_zoom`),
and the radial velocity is of the lower order `τ^(-1/2)`. -/
@[answers zoom : family]
theorem exists_norm_zoom_sub_le (upper : ℝ) (B : ℕ) (R : ℝ) :
    ∃ C τ₀ : ℝ, 0 < C ∧ 0 < τ₀ ∧ ∀ τ : ℝ, 0 < τ → τ ≤ τ₀ → ∀ y : ℝ^3, ‖y‖ ≤ R →
      radialEnergy y ≤ AnnularSlowBase.boxRadius W upper →
      ‖zoom (1 / 2 + F.data.h) (1 / 2) (AnnularSlowBase.velocity H v upper B) τ y -
        limitProfile H v y‖ ≤ C * τ ^ F.data.h := by
  have hh := F.data.h_pos
  have hh1 := F.data.h_lt_half
  have hd := AnnularSlowBase.coefficients_smooth H v
  have hC₀ : 0 < W.axis.normalization⁻¹ := inv_pos.2 W.axis.normalization_pos
  have hκ : 0 ≤ AnnularSlowBase.boxRadius W upper := (boxRadius_pos upper).le
  have hmono := AnnularSlowBase.scales_strictMono H v upper B
  have hadm := AnnularSlowBase.scales_admissible H v upper B
  have hphi : SlowBorelBase.AdmissibleScales F.data.h (AnnularSlowBase.coefficients H v).phi
      (SlowBorelBase.innerBox 0 (AnnularSlowBase.boxRadius W upper))
      (AnnularSlowBase.scales H v upper B) := SlowBorelBase.admissible_component hd hadm 6
  obtain ⟨Ca, τa, hCa, hτa, hax⟩ := exists_axial_zoom H v upper B R
  obtain ⟨Cs, τs, hCs, hτs, -, hsw⟩ := exists_physicalProfile_zoom hh hh1 hκ hd.phi hphi
    (b := 1 + F.data.h) (by linarith) (by linarith) R
  obtain ⟨Cr, hCr, hrad⟩ := exists_partialZ_physicalProfile_le hh hh1 hκ
    (SlowBorelBase.bundleComponent_smooth hd W.axis.normalization 0)
    (SlowBorelBase.admissible_component hd hadm 0) (-CoordinateAlgebra.A F.data.h)
  obtain ⟨τz, hτz, hτz1, hscale⟩ := exists_zoom_scale hh hh1 R
  have hC1 : 0 ≤ |R| * Cr := mul_nonneg (abs_nonneg R) hCr.le
  have hC2 : 0 ≤ 2 * |R| * (W.axis.normalization⁻¹ * Cs) :=
    mul_nonneg (mul_nonneg zero_le_two (abs_nonneg R)) (mul_nonneg hC₀.le hCs.le)
  refine ⟨|R| * Cr + 2 * |R| * (W.axis.normalization⁻¹ * Cs) + Ca, min τa (min τs τz),
    by linarith, lt_min hτa (lt_min hτs hτz), fun τ hτ hττ₀ y hy hY ↦ ?_⟩
  have hτa' : τ ≤ τa := hττ₀.trans (min_le_left _ _)
  have hτs' : τ ≤ τs := hττ₀.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hτz' : τ ≤ τz := hττ₀.trans ((min_le_right _ _).trans (min_le_right _ _))
  have ht : 1 - τ < 1 := by linarith
  obtain ⟨hqτ, hq2, -⟩ := (hscale τ hτ hτz').2 y hy
  have hq1 : PhysicalWaveSum.physicalQ F.data.h (1 - τ, τ ^ (1 / 2 : ℝ) • y) ≤ 1 := by
    linarith [hτz'.trans hτz1]
  have hradx : radialEnergy (τ ^ (1 / 2 : ℝ) • y) ≤ AnnularSlowBase.boxRadius W upper *
      PhysicalWaveSum.physicalQ F.data.h (1 - τ, τ ^ (1 / 2 : ℝ) • y) := by
    have hpow : (τ ^ (1 / 2 : ℝ)) ^ 2 = τ := by
      rw [← Real.sqrt_eq_rpow, Real.sq_sqrt hτ.le]
    rw [LeiRen.HeatExterior.radialEnergy_smul, hpow, mul_comm τ (radialEnergy y)]
    exact mul_le_mul hY hqτ hτ.le hκ
  -- the components of the velocity at the zoomed point
  have hexp : -CoordinateAlgebra.A F.data.h - 1 / 2 = -(1 + F.data.h) := by
    unfold CoordinateAlgebra.A
    ring
  have h0 : AnnularSlowBase.velocity H v upper B (1 - τ, τ ^ (1 / 2 : ℝ) • y) 0 = _ :=
    baseVelocity_apply_zero hmono hh hh1 hd W.axis.normalization ht (τ ^ (1 / 2 : ℝ) • y)
  have h1 : AnnularSlowBase.velocity H v upper B (1 - τ, τ ^ (1 / 2 : ℝ) • y) 1 = _ :=
    baseVelocity_apply_one hmono hh hh1 hd W.axis.normalization ht (τ ^ (1 / 2 : ℝ) • y)
  rw [hexp, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul] at h0 h1
  -- the radial part
  have hZ : |partialZ (SlowBorelBase.streamFactor (AnnularSlowBase.scales H v upper B) F.data.h
      W.axis.normalization (AnnularSlowBase.coefficients H v))
      (profilePoint (1 - τ) (τ ^ (1 / 2 : ℝ) • y))| ≤
      Cr * PhysicalWaveSum.physicalQ F.data.h (1 - τ, τ ^ (1 / 2 : ℝ) • y) ^
        (-CoordinateAlgebra.A F.data.h - CoordinateAlgebra.D F.data.h) :=
    hrad (profilePoint (1 - τ) (τ ^ (1 / 2 : ℝ) • y)) ht hq1
      (inner_mem_innerBox hh hh1 ht hradx)
  have hexp' : -CoordinateAlgebra.A F.data.h - CoordinateAlgebra.D F.data.h = -1 := by
    unfold CoordinateAlgebra.A CoordinateAlgebra.D
    ring
  rw [hexp', Real.rpow_neg_one] at hZ
  have hTs : τ ^ (1 / 2 + F.data.h) * τ ^ (1 / 2 : ℝ) = τ ^ (1 + F.data.h) := by
    rw [← Real.rpow_add hτ]
    congr 1
    ring
  have hT' : τ ^ (1 + F.data.h) = τ * τ ^ F.data.h := by
    rw [Real.rpow_add hτ, Real.rpow_one]
  have hτh : 0 ≤ τ ^ F.data.h := Real.rpow_nonneg hτ.le _
  have hZ' : |τ ^ (1 + F.data.h) * partialZ (SlowBorelBase.streamFactor
      (AnnularSlowBase.scales H v upper B) F.data.h W.axis.normalization
      (AnnularSlowBase.coefficients H v)) (profilePoint (1 - τ) (τ ^ (1 / 2 : ℝ) • y))| ≤
      Cr * τ ^ F.data.h := by
    have h2 : (PhysicalWaveSum.physicalQ F.data.h (1 - τ, τ ^ (1 / 2 : ℝ) • y))⁻¹ ≤ τ⁻¹ :=
      inv_anti₀ hτ hqτ
    rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hτ _), hT']
    calc _ ≤ τ * τ ^ F.data.h * (Cr * τ⁻¹) :=
          mul_le_mul_of_nonneg_left (hZ.trans (mul_le_mul_of_nonneg_left h2 hCr.le))
            (mul_nonneg hτ.le hτh)
      _ = Cr * τ ^ F.data.h * (τ * τ⁻¹) := by ring
      _ = Cr * τ ^ F.data.h := by rw [mul_inv_cancel₀ hτ.ne', mul_one]
  -- the swirl
  have hS := hsw τ hτ hτs' y hy hY
  have key : ∀ P φ : ℝ, τ ^ (1 + F.data.h) * (W.axis.normalization⁻¹ * P) -
      W.axis.normalization⁻¹ * φ = W.axis.normalization⁻¹ * (τ ^ (1 + F.data.h) * P - φ) :=
    fun P φ ↦ by ring
  have hΩ : |τ ^ (1 + F.data.h) * (W.axis.normalization⁻¹ *
      SlowBorelBase.physicalProfile (AnnularSlowBase.scales H v upper B) F.data.h
        (-(1 + F.data.h)) (AnnularSlowBase.coefficients H v).phi
        (profilePoint (1 - τ) (τ ^ (1 / 2 : ℝ) • y))) -
      W.axis.normalization⁻¹ * (AnnularSlowBase.coefficients H v).phi 0 (radialEnergy y, 0)| ≤
      W.axis.normalization⁻¹ * (Cs * τ ^ F.data.h) := by
    rw [key, abs_mul, abs_of_pos hC₀]
    exact mul_le_mul_of_nonneg_left hS hC₀.le
  -- the axial part
  have hA : |τ ^ (1 / 2 + F.data.h) *
      AnnularSlowBase.velocity H v upper B (1 - τ, τ ^ (1 / 2 : ℝ) • y) 2 -
      limitProfile H v y 2| ≤ Ca * τ ^ F.data.h := by
    rw [limitProfile, AxisymmetricResidual.pack_two]
    exact hax τ hτ hτa' y hy hY
  have hyi : ∀ i : Fin 3, |y i| ≤ |R| := fun i ↦ by
    have h2 := (PiLp.norm_apply_le y i).trans hy
    rw [Real.norm_eq_abs] at h2
    exact h2.trans (le_abs_self R)
  have hfin := norm_smul_sub_le_of_components h0 h1 hTs
    (AxisymmetricResidual.pack_zero _ _ _) (AxisymmetricResidual.pack_one _ _ _)
    (hyi 0) (hyi 1) hZ' hΩ hA
  rw [zoom]
  exact hfin.trans_eq (by ring)

/-- **The zoom of the base flow converges.** For every base flow of Section 5 and every
`y ∈ ℝ³` with `r_y²/2 ≤ X_max = AnnularSlowBase.boxRadius W upper`, as `τ ↓ 0`,

`τ^(1/2 + h) • u_B (1 - τ, √τ • y) → V₀ (y) = limitProfile H v y`.

The convergence is uniform on the sets `‖y‖ ≤ R`, `r_y²/2 ≤ X_max`, with rate `τ^h`
(`exists_norm_zoom_sub_le`). -/
theorem tendsto_zoom (upper : ℝ) (B : ℕ) {y : ℝ^3}
    (hY : radialEnergy y ≤ AnnularSlowBase.boxRadius W upper) :
    Tendsto (fun τ : ℝ ↦
        zoom (1 / 2 + F.data.h) (1 / 2) (AnnularSlowBase.velocity H v upper B) τ y)
      (𝓝[>] 0) (𝓝 (limitProfile H v y)) := by
  obtain ⟨C, τ₀, -, hτ₀, hb⟩ := exists_norm_zoom_sub_le H v upper B ‖y‖
  exact tendsto_of_norm_sub_le_rpow F.data.h_pos hτ₀ fun τ hτ hτle ↦ hb τ hτ hτle y le_rfl hY

/-- **The zoom limit of the swirl of the base flow.** For every base flow of Section 5 and
every `R` there are `C, τ₀ > 0` such that for `0 < τ ≤ τ₀` and every `y ∈ ℝ³` with `‖y‖ ≤ R` and
`r_y²/2 ≤ X_max = AnnularSlowBase.boxRadius W upper`, the zoom
`Z = τ^(1/2 + h) • u_B (1 - τ, √τ • y)` satisfies

`|y₀ Z 1 - y₁ Z 0 - r_y E₀ (r_y²/2, 0)| ≤ C τ^h`,

with `r_y = √(2 · radialEnergy y)` and `E₀ = SlowBorelBase.leadingSwirl` the swirl profile of
order zero. Here `y₀ Z 1 - y₁ Z 0` is `r_y` times the swirl component of `Z`. -/
theorem exists_swirl_zoom (upper : ℝ) (B : ℕ) (R : ℝ) :
    ∃ C τ₀ : ℝ, 0 < C ∧ 0 < τ₀ ∧ ∀ τ : ℝ, 0 < τ → τ ≤ τ₀ → ∀ y : ℝ^3, ‖y‖ ≤ R →
      radialEnergy y ≤ AnnularSlowBase.boxRadius W upper →
      |y 0 * zoom (1 / 2 + F.data.h) (1 / 2) (AnnularSlowBase.velocity H v upper B) τ y 1 -
          y 1 * zoom (1 / 2 + F.data.h) (1 / 2) (AnnularSlowBase.velocity H v upper B) τ y 0 -
        Real.sqrt (2 * radialEnergy y) * SlowBorelBase.leadingSwirl W.axis.normalization
          (AnnularSlowBase.coefficients H v) (radialEnergy y, 0)| ≤ C * τ ^ F.data.h := by
  obtain ⟨C, τ₀, hC, hτ₀, hb⟩ := exists_norm_zoom_sub_le H v upper B R
  have hR : 0 < 2 * |R| + 1 := by positivity
  refine ⟨(2 * |R| + 1) * C, τ₀, mul_pos hR hC, hτ₀, fun τ hτ hττ₀ y hy hY ↦ ?_⟩
  have hn := hb τ hτ hττ₀ y hy hY
  have hyi : ∀ i : Fin 3, |y i| ≤ |R| := fun i ↦ by
    have h2 := (PiLp.norm_apply_le y i).trans hy
    rw [Real.norm_eq_abs] at h2
    exact h2.trans (le_abs_self R)
  -- for the limit profile the expression is `r_y E₀ (r_y²/2, 0)`; it is linear in the field
  have hV : y 0 * limitProfile H v y 1 - y 1 * limitProfile H v y 0 =
      Real.sqrt (2 * radialEnergy y) * SlowBorelBase.leadingSwirl W.axis.normalization
        (AnnularSlowBase.coefficients H v) (radialEnergy y, 0) := by
    have h3 : Real.sqrt (2 * radialEnergy y) * Real.sqrt (2 * radialEnergy y) =
        2 * radialEnergy y :=
      Real.mul_self_sqrt (mul_nonneg zero_le_two (radialEnergy_nonneg y))
    have h4 : 2 * radialEnergy y = y 0 ^ 2 + y 1 ^ 2 := by
      unfold radialEnergy
      ring
    rw [limitProfile, AxisymmetricResidual.pack_one, AxisymmetricResidual.pack_zero]
    change _ = Real.sqrt (2 * radialEnergy y) * (Real.sqrt (2 * radialEnergy y) /
      W.axis.normalization * (AnnularSlowBase.coefficients H v).phi 0 (radialEnergy y, 0))
    linear_combination
      (-(W.axis.normalization⁻¹ *
        (AnnularSlowBase.coefficients H v).phi 0 (radialEnergy y, 0))) * h4 +
      (-(W.axis.normalization⁻¹ *
        (AnnularSlowBase.coefficients H v).phi 0 (radialEnergy y, 0))) * h3
  rw [← hV]
  generalize zoom (1 / 2 + F.data.h) (1 / 2) (AnnularSlowBase.velocity H v upper B) τ y = Z
    at hn ⊢
  have hd : ∀ i : Fin 3, |Z i - limitProfile H v y i| ≤ C * τ ^ F.data.h := fun i ↦ by
    have h2 := PiLp.norm_apply_le (Z - limitProfile H v y) i
    rw [Real.norm_eq_abs, PiLp.sub_apply] at h2
    exact h2.trans hn
  have hCτ : 0 ≤ C * τ ^ F.data.h := mul_nonneg hC.le (Real.rpow_nonneg hτ.le _)
  have hid : y 0 * Z 1 - y 1 * Z 0 -
      (y 0 * limitProfile H v y 1 - y 1 * limitProfile H v y 0) =
      y 0 * (Z 1 - limitProfile H v y 1) + -(y 1 * (Z 0 - limitProfile H v y 0)) := by ring
  rw [hid]
  refine (abs_add_le _ _).trans ?_
  rw [abs_neg, abs_mul, abs_mul]
  have h5 := mul_le_mul (hyi 0) (hd 1) (abs_nonneg _) (abs_nonneg R)
  have h6 := mul_le_mul (hyi 1) (hd 0) (abs_nonneg _) (abs_nonneg R)
  linarith

/-- **The base flow against its self-similar leading part.** For every base flow of Section 5
and every `R` there are `C, τ₀ > 0` such that for `1 - τ₀ ≤ t < 1` and every `x` with
`‖x‖ ≤ R √(1 - t)` and `r²/2 ≤ X_max (1 - t)`, `X_max = AnnularSlowBase.boxRadius W upper`,

`‖u_B (t, x) - (1 - t)^(-(1/2 + h)) • V₀ ((1 - t)^(-1/2) • x)‖ ≤ C (1 - t)^(-1/2)`.

The second term is `field (1/2 + h) (1/2) V₀`, the self-similar field with speed exponent
`1/2 + h`, length exponent `1/2` and profile `V₀ = limitProfile H v`. Times `(1 - t)^(1/2 + h)`
the error is at most `C (1 - t)^h` on the stated region; no relative error bound at zeros of
`V₀` is asserted. No equality is claimed. For the velocity of the construction an equality on a
cylinder is excluded by `scheduleVelocity_not_selfSimilarOn` of `OriginGradient.lean`. -/
theorem exists_norm_sub_field_le (upper : ℝ) (B : ℕ) (R : ℝ) :
    ∃ C τ₀ : ℝ, 0 < C ∧ 0 < τ₀ ∧ ∀ t : ℝ, 1 - τ₀ ≤ t → t < 1 → ∀ x : ℝ^3,
      ‖x‖ ≤ R * (1 - t) ^ (1 / 2 : ℝ) →
      radialEnergy x ≤ AnnularSlowBase.boxRadius W upper * (1 - t) →
      ‖AnnularSlowBase.velocity H v upper B (t, x) -
        field (1 / 2 + F.data.h) (1 / 2) (limitProfile H v) (t, x)‖ ≤
        C * (1 - t) ^ (-(1 / 2 : ℝ)) := by
  obtain ⟨C, τ₀, hC, hτ₀, hb⟩ := exists_norm_zoom_sub_le H v upper B R
  refine ⟨C, τ₀, hC, hτ₀, fun t htτ ht x hx hrad ↦ ?_⟩
  have hτ : 0 < 1 - t := sub_pos.2 ht
  have hinv : (1 - t) ^ (1 / 2 : ℝ) * (1 - t) ^ (-(1 / 2 : ℝ)) = 1 := by
    rw [← Real.rpow_add hτ, add_neg_cancel, Real.rpow_zero]
  have hxy : (1 - t) ^ (1 / 2 : ℝ) • ((1 - t) ^ (-(1 / 2 : ℝ)) • x) = x := by
    rw [smul_smul, hinv, one_smul]
  have hy : ‖(1 - t) ^ (-(1 / 2 : ℝ)) • x‖ ≤ R := by
    rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hτ.le _)]
    calc (1 - t) ^ (-(1 / 2 : ℝ)) * ‖x‖
        ≤ (1 - t) ^ (-(1 / 2 : ℝ)) * (R * (1 - t) ^ (1 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_left hx (Real.rpow_nonneg hτ.le _)
      _ = R * ((1 - t) ^ (1 / 2 : ℝ) * (1 - t) ^ (-(1 / 2 : ℝ))) := by ring
      _ = R := by rw [hinv, mul_one]
  have hY : radialEnergy ((1 - t) ^ (-(1 / 2 : ℝ)) • x) ≤
      AnnularSlowBase.boxRadius W upper := by
    have hpow : ((1 - t) ^ (-(1 / 2 : ℝ))) ^ 2 = (1 - t)⁻¹ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hτ.le]
      norm_num [Real.rpow_neg_one]
    rw [LeiRen.HeatExterior.radialEnergy_smul, hpow, inv_mul_le_iff₀ hτ]
    exact hrad.trans_eq (mul_comm _ _)
  have hz := hb (1 - t) hτ (by linarith) ((1 - t) ^ (-(1 / 2 : ℝ)) • x) hy hY
  rw [zoom, sub_sub_cancel, hxy] at hz
  have hfac : AnnularSlowBase.velocity H v upper B (t, x) -
      field (1 / 2 + F.data.h) (1 / 2) (limitProfile H v) (t, x) =
      (1 - t) ^ (-(1 / 2 + F.data.h)) •
        ((1 - t) ^ (1 / 2 + F.data.h) • AnnularSlowBase.velocity H v upper B (t, x) -
          limitProfile H v ((1 - t) ^ (-(1 / 2 : ℝ)) • x)) := by
    rw [field_apply, smul_sub, smul_smul, ← Real.rpow_add hτ, neg_add_cancel, Real.rpow_zero,
      one_smul]
  rw [hfac, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hτ.le _)]
  refine (mul_le_mul_of_nonneg_left hz (Real.rpow_nonneg hτ.le _)).trans_eq ?_
  rw [mul_left_comm, ← Real.rpow_add hτ]
  congr 2
  ring

end Base

/-! ## The flow of the construction off the active cone -/

section Fields

open CorrectionInitialization

variable (B : ℕ) {N0 : ℕ} (hN : SelectedCarrierGeometry.geometricThreshold ≤ N0) {a : ℕ → ℕ}

/-- The zoom of the compact velocity on a set of points `y` whose zoomed points
`(1 - τ, √τ • y)` are off the active cone for small `τ`: there the velocity is the base
velocity (`LeiRen.HeatExterior.exists_fields_cylinder`), so `exists_norm_zoom_sub_le`
applies. -/
private theorem exists_norm_zoom_fields_sub_le (hmono : StrictMono a) (ha0 : 0 < a 0) (R : ℝ)
    {S : Set ℝ^3} {τ₁ : ℝ} (hτ₁ : 0 < τ₁)
    (hS : ∀ τ : ℝ, 0 < τ → τ ≤ τ₁ → ∀ y ∈ S, ‖y‖ ≤ R →
      radialEnergy y ≤ AnnularSlowBase.boxRadius SelectedPrimary.nominal SelectedPrimary.upper ∧
      (radialEnergy (τ ^ (1 / 2 : ℝ) • y) <
          NominalConeAssembly.activeLeft SelectedPrimary.nominal *
            PhysicalWaveSum.physicalQ SelectedPrimary.h (1 - τ, τ ^ (1 / 2 : ℝ) • y) ∨
        NominalConeAssembly.activeRight SelectedPrimary.nominal *
            PhysicalWaveSum.physicalQ SelectedPrimary.h (1 - τ, τ ^ (1 / 2 : ℝ) • y) <
          radialEnergy (τ ^ (1 / 2 : ℝ) • y))) :
    ∃ C τ₀ : ℝ, 0 < C ∧ 0 < τ₀ ∧ ∀ τ : ℝ, 0 < τ → τ ≤ τ₀ → ∀ y ∈ S, ‖y‖ ≤ R →
      ‖zoom (1 / 2 + SelectedPrimary.h) (1 / 2) (StageWindow.velocity B N0 hN a) τ y -
        limitProfile SelectedPrimary.certificate SelectedPrimary.modulation y‖ ≤
        C * τ ^ SelectedPrimary.h := by
  obtain ⟨ε, hε, hcyl⟩ := LeiRen.HeatExterior.exists_fields_cylinder B hN hmono ha0
  obtain ⟨C, τ₂, hC, hτ₂, hb⟩ := exists_norm_zoom_sub_le SelectedPrimary.certificate
    SelectedPrimary.modulation SelectedPrimary.upper B R
  have hR' : 0 < |R| + 1 := by positivity
  have hε2 : 0 < (ε / (|R| + 1)) ^ 2 := by positivity
  refine ⟨C, min (min τ₁ τ₂) (min (ε / 2) ((ε / (|R| + 1)) ^ 2 / 2)), hC,
    lt_min (lt_min hτ₁ hτ₂) (lt_min (half_pos hε) (half_pos hε2)),
    fun τ hτ hττ₀ y hyS hy ↦ ?_⟩
  have hτ1 : τ ≤ τ₁ := hττ₀.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hτ2 : τ ≤ τ₂ := hττ₀.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hτε : τ < ε :=
    (hττ₀.trans ((min_le_right _ _).trans (min_le_left _ _))).trans_lt (half_lt_self hε)
  have hτR : τ < (ε / (|R| + 1)) ^ 2 :=
    (hττ₀.trans ((min_le_right _ _).trans (min_le_right _ _))).trans_lt (half_lt_self hε2)
  obtain ⟨hbox, hoff⟩ := hS τ hτ hτ1 y hyS hy
  have hnorm : ‖τ ^ (1 / 2 : ℝ) • y‖ < ε := by
    have hsq : τ ^ (1 / 2 : ℝ) = Real.sqrt τ := (Real.sqrt_eq_rpow τ).symm
    have hsqrtτ : Real.sqrt τ < ε / (|R| + 1) := by
      rw [Real.sqrt_lt' (div_pos hε hR')]
      exact hτR
    rw [norm_smul, hsq, Real.norm_of_nonneg (Real.sqrt_nonneg τ)]
    calc Real.sqrt τ * ‖y‖ ≤ Real.sqrt τ * (|R| + 1) :=
          mul_le_mul_of_nonneg_left (hy.trans ((le_abs_self R).trans (by linarith)))
            (Real.sqrt_nonneg τ)
      _ < ε / (|R| + 1) * (|R| + 1) := mul_lt_mul_of_pos_right hsqrtτ hR'
      _ = ε := div_mul_cancel₀ ε hR'.ne'
  have heq := ((hcyl (1 - τ) (by linarith) (by linarith) (τ ^ (1 / 2 : ℝ) • y) hnorm).1
    hoff).1
  have hz : zoom (1 / 2 + SelectedPrimary.h) (1 / 2) (StageWindow.velocity B N0 hN a) τ y =
      zoom (1 / 2 + SelectedPrimary.h) (1 / 2) (AnnularSlowBase.velocity
        SelectedPrimary.certificate SelectedPrimary.modulation SelectedPrimary.upper B) τ y := by
    rw [zoom, zoom, heq]
  rw [hz]
  exact hb τ hτ hτ2 y hy hbox

/-- **The zoom of the flow in the core, between the axis and the active cone.** Named field:
the compact velocity `u = StageWindow.velocity B N0 hN a`, for a strictly increasing schedule
`a` with `a₀ > 0`. For every `R` there are `C, τ₀ > 0` such that for `0 < τ ≤ τ₀` and every
`y ∈ ℝ³` with `‖y‖ ≤ R` and `r_y²/2 < X_a` (the left end `NominalConeAssembly.activeLeft` of the
active cone of the profile of the construction),

`‖τ^(1/2 + h) • u (1 - τ, √τ • y) - V₀ (y)‖ ≤ C τ^h`,

with `h = SelectedPrimary.h` and `V₀` the limit profile of the base flow of the construction.
There the velocity is the base velocity: the similarity scale of the zoomed point is at least
`τ`, so its similarity radius is at most `r_y²/2`. `C`, `τ₀` are existential; they depend on
`R`, the budget, the threshold and the schedule, not on the distance of `y` to the cone. -/
theorem exists_norm_zoom_fields_core (hmono : StrictMono a) (ha0 : 0 < a 0) (R : ℝ) :
    ∃ C τ₀ : ℝ, 0 < C ∧ 0 < τ₀ ∧ ∀ τ : ℝ, 0 < τ → τ ≤ τ₀ → ∀ y : ℝ^3, ‖y‖ ≤ R →
      radialEnergy y < NominalConeAssembly.activeLeft SelectedPrimary.nominal →
      ‖zoom (1 / 2 + SelectedPrimary.h) (1 / 2) (StageWindow.velocity B N0 hN a) τ y -
        limitProfile SelectedPrimary.certificate SelectedPrimary.modulation y‖ ≤
        C * τ ^ SelectedPrimary.h := by
  have hh := SelectedPrimary.outgoing.data.h_pos
  have hh1 := SelectedPrimary.outgoing.data.h_lt_half
  have hXa := NominalConeAssembly.activeLeft_pos SelectedPrimary.nominal
  have hXab := LeadingStressWeights.activeLeft_lt_activeRight SelectedPrimary.nominal
  obtain ⟨τz, hτz, -, hscale⟩ := exists_zoom_scale hh hh1 R
  obtain ⟨C, τ₀, hC, hτ₀, hb⟩ := exists_norm_zoom_fields_sub_le B hN hmono ha0 R
    (S := {y | radialEnergy y < NominalConeAssembly.activeLeft SelectedPrimary.nominal}) hτz
    fun τ hτ hττz y hyS hy ↦ by
      have hY : radialEnergy y < NominalConeAssembly.activeLeft SelectedPrimary.nominal := hyS
      obtain ⟨hqτ, -, -⟩ := (hscale τ hτ hττz).2 y hy
      have hpow : (τ ^ (1 / 2 : ℝ)) ^ 2 = τ := by
        rw [← Real.sqrt_eq_rpow, Real.sq_sqrt hτ.le]
      refine ⟨hY.le.trans (hXab.le.trans (le_max_right _ _)), Or.inl ?_⟩
      rw [LeiRen.HeatExterior.radialEnergy_smul, hpow]
      calc τ * radialEnergy y
          < τ * NominalConeAssembly.activeLeft SelectedPrimary.nominal :=
          mul_lt_mul_of_pos_left hY hτ
        _ = NominalConeAssembly.activeLeft SelectedPrimary.nominal * τ := mul_comm _ _
        _ ≤ NominalConeAssembly.activeLeft SelectedPrimary.nominal *
            PhysicalWaveSum.physicalQ SelectedPrimary.h (1 - τ, τ ^ (1 / 2 : ℝ) • y) :=
          mul_le_mul_of_nonneg_left hqτ hXa.le
  exact ⟨C, τ₀, hC, hτ₀, fun τ hτ hττ₀ y hy hY ↦ hb τ hτ hττ₀ y hY hy⟩

/-- **The zoom of the flow between the cone and twice its right end.** Named field: the
compact velocity `u = StageWindow.velocity B N0 hN a`, for a strictly increasing schedule `a`
with `a₀ > 0`. For every `κ > X_b` (the right end `NominalConeAssembly.activeRight` of the
active cone of the profile of the construction) and every `R` there are `C, τ₀ > 0` such that
for `0 < τ ≤ τ₀` and every `y ∈ ℝ³` with `‖y‖ ≤ R` and `κ ≤ r_y²/2 ≤ 2 X_b`,

`‖τ^(1/2 + h) • u (1 - τ, √τ • y) - V₀ (y)‖ ≤ C τ^h`,

with `h = SelectedPrimary.h` and `V₀` the limit profile of the base flow of the construction.
There the velocity is the base velocity, and `2 X_b = SelectedPrimary.upper` is the radius of
the profile rectangle of that base flow. For `r_y²/2 > e^(1/5) X_b` the zoom is the heat swirl
exactly (`SelfSimilar.zoom_exterior`). `C`, `τ₀` are existential. -/
theorem exists_norm_zoom_fields_collar (hmono : StrictMono a) (ha0 : 0 < a 0) {κ : ℝ}
    (hκ : NominalConeAssembly.activeRight SelectedPrimary.nominal < κ) (R : ℝ) :
    ∃ C τ₀ : ℝ, 0 < C ∧ 0 < τ₀ ∧ ∀ τ : ℝ, 0 < τ → τ ≤ τ₀ → ∀ y : ℝ^3, ‖y‖ ≤ R →
      κ ≤ radialEnergy y →
      radialEnergy y ≤ 2 * NominalConeAssembly.activeRight SelectedPrimary.nominal →
      ‖zoom (1 / 2 + SelectedPrimary.h) (1 / 2) (StageWindow.velocity B N0 hN a) τ y -
        limitProfile SelectedPrimary.certificate SelectedPrimary.modulation y‖ ≤
        C * τ ^ SelectedPrimary.h := by
  have hh := SelectedPrimary.outgoing.data.h_pos
  have hh1 := SelectedPrimary.outgoing.data.h_lt_half
  have hXb := LeadingStressWeights.activeRight_pos SelectedPrimary.nominal
  obtain ⟨τ₁, hτ₁, hlt⟩ := exists_lt_radialEnergy_zoom hh hh1 hXb hκ R
  obtain ⟨C, τ₀, hC, hτ₀, hb⟩ := exists_norm_zoom_fields_sub_le B hN hmono ha0 R
    (S := {y | κ ≤ radialEnergy y ∧
      radialEnergy y ≤ 2 * NominalConeAssembly.activeRight SelectedPrimary.nominal}) hτ₁
    fun τ hτ hττ₁ y hyS hy ↦
      ⟨hyS.2.trans (le_max_left SelectedPrimary.upper _), Or.inr (hlt τ hτ hττ₁ y hy hyS.1)⟩
  exact ⟨C, τ₀, hC, hτ₀, fun τ hτ hττ₀ y hy hY hY2 ↦ hb τ hτ hττ₀ y ⟨hY, hY2⟩ hy⟩

end Fields

end NavierStokes.SelfSimilar.BaseZoom
