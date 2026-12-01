/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
import NavierStokes.Base
import PDE.Hyperbolic.NonlinearWave.SmallData.Classical.LocalPower.LowerPower.InitialAcceleration
import Questions.NavierStokes

/-!
# The angular velocity of the base flow on the axis

## Motivation

Question `perturbation` (Hou's first question; thought experiment `perturb`): how fast does the
base flow rotate about its axis, and what happens to its vertical vorticity at the origin along
the flow? The answer is an angular velocity `Ω` and one number `κ`. The statement that uses
them is `NavierStokesR3.breakdown_scalar_curl`, on the multiples `c(t) u` of the constructed
flow: the curl of the force at the origin gives the amplitude equation
`(1 - t) c' = κ (c² - c)`, and its conclusions need `κ > 0`. This module follows the swirl
coefficient `φ` of the base flow of the library down to the natural entrance profile, states
what the records of the library keep of this datum, and bounds `κ` from below.

## The idea

Near the axis the azimuthal velocity of the base flow is the distance to the axis times an
angular velocity. In the paper the leading profile has `u_θ = q^(-A) E`, `E = C⁻¹ √(2X) φ`
(equations (4.3) to (4.5)), and on the axis the datum `φ (0, η) = φ∗ (η) = exp (Λ ∫₀^η ζ∗)` of
(B.3). So the base flow rotates about the axis with the angular velocity
`C⁻¹ q^(-(1 + h)) φ∗ (η)`; the azimuthal velocity itself vanishes on the axis. Only the leading
order contributes on the axis, because the corrections of positive order vanish there. At the
origin the angular velocity is therefore `Ω = C⁻¹ φ (0) (1 - t)^(-(1 + h))`, and it is positive:
the core of the base flow rotates. The horizontal derivatives of the velocity at an axis point
are `∂₀ u₁ = Ω` and `∂₁ u₀ = -Ω`, so the vertical vorticity is `2 Ω`. The axial velocity
`j (1 - t)^(-(1/2 + h))` carries `Ω` along the axis and the axial strain `4 / (1 - t)`
stretches it; together they give `u_z ∂_z Ω - (4 / (1 - t)) Ω = -κ Ω / (1 - t)` at the origin,
with `κ = 4 - j φ' (0) / φ (0)`. The logarithmic derivative of `φ` at `η = 0` is that of the
angular profile of the natural entrance profile, and the formula for the angular source `S_q`
of (4.9) at the axis point `(X, η) = (0, 0)` turns it into `κ = 1 + h + S_q (0, 0)`. The lower
bound (B.17) of the source then bounds `κ` from below.

What the records keep. The natural entrance profile is stored as
`NaturalProfile.ProfileFamily`: an amplitude `a₀ (η) = exp (Λ ∫₀^η ζ∗) / C` times a scaled
angular factor `Φ (Λ X, η)`. The factor is built with `Φ (0, η) = 1` (Proposition B.2 of the
paper, after (B.12); `NaturalAxisBridge.IsScaledSolution.phi_axis`), but no field of the record
`NaturalEntrance.EntranceProfile`, in which the profile is stored, states it: the differential
system `NaturalProfile.IsNaturalSolution` has the axis values of the axial profile and not of
the angular one. So the value of the swirl coefficient on the axis is known up to the positive
factor `Φ (0, η)`. The record also bounds the coefficients of the profile
(`NaturalEntrance.CoefficientProfile.norm_error`), hence `Φ (0, η) - 1` and `∂_η Φ (0, η)` by a
constant over `Λ`; this file does not use that bound. The record keeps the lower bound (B.17) of
the angular source `S_q` (`EntranceProfile.source_lower`), also at `X = 0`, and at the point
`(X, η) = (0, 0)` this is a lower bound for `κ`:
`κ = 1 + h + S_q (0, 0) > 7/2 + h + (19/20) Λ j² / (j² + σ²)`.

## Main results

* **definition** `NavierStokes.AxisSwirl.amplitude`: `amplitude W η` is the amplitude
  `a₀ (η) = exp (Λ ∫₀^η ζ∗) / C` of the nominal profile `W`, with `Λ = W.axis.scale` and
  `C = W.axis.normalization`.
* **definition** `NavierStokes.AxisSwirl.factor`: `factor W η` is the scaled angular factor
  `Φ (0, η)` of the natural entrance profile of `W` on the axis.
* **definition** `NavierStokes.AxisSwirl.phiAxis`: `phiAxis H v η` is the swirl coefficient of
  order zero of the base flow on the axis, `(AnnularSlowBase.coefficients H v).phi 0 (0, η)`.
  Below `φ` is this function of `η`.
* **definition** `NavierStokes.AxisSwirl.angularVelocity`: `angularVelocity H v upper B t z` is
  minus the `s`-derivative of the swirl potential of the base flow at the axis point of height
  `z` at time `t`. By `velocity_one_eq` the second component of the base velocity at
  `(x₀, 0, z)` is `x₀` times minus the `s`-derivative of the swirl potential at `s = x₀² / 2`, so
  this is the angular velocity of the base flow on the axis.
* **definition** `NavierStokes.AxisSwirl.exponent`: `exponent H v` is the number
  `κ = 4 - j · φ' (0) / φ (0)`. For a flow with the vorticity of the base flow at the origin, the
  amplitude equation `(1 - t) c' = κ (c² - c)` of a multiple `c(t) u`, without the term of the
  force, has the solutions `(c - 1) / c ∝ (1 - t)^(-κ)` (`NavierStokesR3.AxisCurl`); hence the
  name.

The statements are for a nominal profile `W`, a cone certificate `H` and a finite modulation
`v`, every `upper` and every `B`, as in `NavierStokes.AnnularSlowBase`. `f`, `U` and `Ū` are the
angular profile, the axial profile and its radial average of the natural entrance profile of
`W`, and `h`, `j`, `σ`, `Λ`, `C` its parameters.

* **family** `NavierStokes.AxisSwirl.nominal_f_axis`:
  `W.f (0, η) = amplitude W η · factor W η` for every `η`.
* **family** `NavierStokes.AxisSwirl.family_f_axis_pos`, `NavierStokes.AxisSwirl.factor_pos`,
  `NavierStokes.AxisSwirl.phiAxis_pos`: `f (0, η) > 0`, `factor W η > 0` and `phiAxis H v η > 0`
  for `η ∈ [-1, 1]`.
* **family** `NavierStokes.AxisSwirl.transport_axis`, `NavierStokes.AxisSwirl.source_axis`: on
  the axis, for `η ∈ [-1, 1]`, the transport coefficients of the profile equations are `W∗ (η)`
  and `H∗ (η)` of (B.1), and the angular source is
  `S_q = -W∗ - h (1 - 2 η U∗) - H∗ ∂_η f / f`.
* **family** `NavierStokes.AxisSwirl.source_axis_gt`: for `η ∈ [-1, 1]`,
  `S_q (0, η) > 5/2 + (19/20) L Λ χ`, the bound (B.17) on the axis.
* **family** `NavierStokes.AxisSwirl.phiAxis_eq`: for `η ∈ [-1, 1]`,
  `phiAxis H v η = C · (amplitude W η · factor W η)`.
* **family** `NavierStokes.AxisSwirl.angularVelocity_eq`: for `t < 1` and every `z`,
  `angularVelocity H v upper B t z = C⁻¹ q^(-A - 1/2) phiAxis H v η`, with `q`, `η` the
  similarity coordinates of the axis point; the positive orders of the base flow vanish on the
  axis.
* **family** `NavierStokes.AxisSwirl.angularVelocity_zero`,
  `NavierStokes.AxisSwirl.angularVelocity_zero_pos`: at the origin the angular velocity is
  `C⁻¹ (1 - t)^(-A - 1/2) phiAxis H v 0`, and it is positive: the core of the base flow rotates.
* **family** `NavierStokes.AxisSwirl.angularVelocity_hasDerivAt`: at `z = 0` the angular
  velocity has the `z`-derivative `C⁻¹ (1 - t)^(-3/2) φ' (0)`.
* **family** `NavierStokes.AxisSwirl.base_contDiffAt`: before time one the base velocity is
  smooth in space.
* **family** `NavierStokes.AxisSwirl.hasDerivAt_velocity_one`,
  `NavierStokes.AxisSwirl.hasDerivAt_velocity_zero`,
  `NavierStokes.AxisSwirl.spatialDerivative_axis`, `NavierStokes.AxisSwirl.vorticity_axis`: at
  an axis point `x` and a time `t < 1` the base velocity has `∂₀ u₁ = Ω`, `∂₁ u₀ = -Ω` and the
  vertical vorticity `∂₀ u₁ - ∂₁ u₀ = 2 Ω`, with `Ω = angularVelocity H v upper B t x₂`. The
  first two are derivatives along the coordinate lines; the last two are stated for
  `ProblemStatement.spatialDerivative`.
* **family** `NavierStokes.AxisSwirl.advection_identity`: for `t < 1`, with `u_z` the axial base
  velocity at the origin and `Ω` the angular velocity,
  `u_z ∂_z Ω - (4 / (1 - t)) Ω = -κ Ω / (1 - t)` at the origin. The number `4 / (1 - t)` is the
  axial strain of the base flow at the origin; it enters as a number.
* **family** `NavierStokes.AxisSwirl.exponent_eq`:
  `κ = 4 + Λ j² / (j² + σ²) - j · factor' (0) / factor (0)`.
* **family** `NavierStokes.AxisSwirl.exponent_eq_source`: `κ = 1 + h + S_q (0, 0)`.
* **family** `NavierStokes.AxisSwirl.exponent_gt`, `NavierStokes.AxisSwirl.one_add_le_exponent`,
  `NavierStokes.AxisSwirl.exponent_pos`: `κ > 7/2 + h + (19/20) Λ j² / (j² + σ²)`; in particular
  `κ ≥ 1 + h` and `κ > 0`.

## Relations

* Inside the module: `exponent_gt` follows from `source_axis_gt` at `η = 0` and
  `exponent_eq_source`, and `exponent_eq_source` from `source_axis` and `phiAxis_logDeriv`.
  `seven_halves_lt_exponent`, `one_add_le_exponent` and `exponent_pos` are corollaries of
  `exponent_gt`. `vorticity_axis` is a corollary of `spatialDerivative_axis`, and
  `angularVelocity_zero` is the case `z = 0` of `angularVelocity_eq`.
* Used from the default library: the base flow `NavierStokes.AnnularSlowBase` with its velocity
  at the origin (`NavierStokes.AnnularSlowBase.origin`), the vanishing of the positive orders on
  the axis (`NavierStokes.EntranceAlignedBase.modulated_positive_axis`) and the lower bound
  (B.17) of the angular source (the field `source_lower` of
  `NavierStokes.NaturalEntrance.EntranceProfile`).
* Used later: `NavierStokes.CoreCurl.curlZ_velocity`, `NavierStokes.CoreCurl.curlZ_advection`
  and `NavierStokes.CoreCurl.originCurl` compute from these statements the two curls of the base
  flow at the origin, with `κ > 0` from `exponent_pos`. `NavierStokesR3.CoreIsBase.originCurl`
  carries them to the constructed flow, and `NavierStokesR3.breakdown_scalar_curl` states the
  two conclusions on its multiples. `NavierStokes.OriginStrain.spatialDerivative_base_axis`
  proves the axial strain `4 / (1 - t)`, and `NavierStokes.SelfSimilar.base_gradient` collects
  the nine entries of the gradient of the base velocity at the origin.

## What stays open

Not proved in this file:

* That `factor W η = 1`. This is the normalization of Proposition B.2 (after (B.12)) and it holds
  for the profile that the library constructs, but no record keeps it:
  `NaturalProfile.reconstruct_solution` passes from `IsScaledSolution`, which has `phi_axis`, to
  `IsNaturalSolution`, which has `U_axis` and `average_axis` only, and
  `NaturalProfile.ProfileFamily` stores the latter. Therefore the value `phiAxis H v 0`, the sign
  of `φ' (0)`, the value `κ = 4 + Λ j² / (j² + σ²)` and the inequality `κ > 4` are not theorems
  here. With the normalization, `exponent_eq` would give that value, because the last term of
  `exponent_eq` would vanish. What this file proves from the records is the lower bound
  `exponent_gt`; the bound `CoefficientProfile.norm_error` is not evaluated here.
* The axial strain `4 / (1 - t)` of the base flow at the origin is not proved in this file; it
  is `NavierStokes.OriginStrain.spatialDerivative_base_axis`. `advection_identity` is an identity
  between the axial velocity at the origin, the angular velocity, its derivative and this
  number. It does not test the number: the `4` in the definition of `κ` and the `4` of the
  identity cancel.
* Anything about the flow of Theorem 1.1, about forces, or about perturbed flows. These are
  statements about the base flow on its axis and about the natural entrance profile.

## Implementation notes

No private declaration of another module is used. The chain for `phiAxis` is
`EntranceAlignedBase.modulated_zero_fields`, the field `fields` of
`ModulatedProfileAssembly.Witness.finiteModification`, `NominalProfile.Witness.seed_agreement`
and `NominalProfile.Controls.seed_initial`; it is the chain of
`ConstructedSlowBase.modified_leading_axis` for the axial coefficient, read for the angular one.

The derivatives along the coordinate lines need no differentiability of the velocity: in the
plane `x₁ = 0` the second component of the base velocity is `x₀` times a function that is
continuous along the line, and likewise for the first component in the plane `x₀ = 0`. The
statements for `ProblemStatement.spatialDerivative` use that the base velocity is smooth before
time one (`base_contDiffAt`, from `AnnularSlowBase.velocity_smooth`).

`realGradient_zero` is a fact about `NavierStokes.NaturalAxisCoefficients` that is stated here
because this file may not change that module.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Equations (4.3) to (4.5): the leading field near the axis; (4.9): the angular source `S_q`;
  (B.1) to (B.3): the axis data
  `U∗ = 4η + j`, `H∗`, `W∗`, `ζ∗` and `φ∗`; Proposition B.2 with (B.12) and (B.15): the scaled
  angular factor, which is `1` on the axis, and the profile equations; Proposition B.3 with
  (B.17): the lower bound of the angular source; Lemma 5.1: the positive orders vanish on the
  axis.
-/

noncomputable section

open Set Filter
open scoped Topology ContDiff

namespace NavierStokes.AxisSwirl

open SlowBorelBase NaturalAxisCoefficients

/-! ## The nominal profile on the axis -/

section Nominal

variable {F : OutgoingProfile.Profile} (W : NominalProfile.Witness F)

/-- The amplitude `a₀ (η) = exp (Λ ∫₀^η ζ∗) / C` of the nominal profile, with the scale
`Λ = W.axis.scale` and the normalization `C = W.axis.normalization` of its axis stage. -/
def amplitude (eta : ℝ) : ℝ :=
  realAmplitude F.data.h W.axis.j W.axis.preparation.sigma W.axis.scale W.axis.normalization eta

/-- The scaled angular factor `Φ (0, η)` of the natural entrance profile on the axis. The
construction of the library gives it the value `1` (Proposition B.2 of the paper); the
records do not keep this fact. -/
def factor (eta : ℝ) : ℝ := W.axis.natural.profile.family.phi (0, eta)

/-- The amplitude is positive. -/
theorem amplitude_pos (eta : ℝ) : 0 < amplitude W eta :=
  realAmplitude_pos _ _ _ _ W.axis.normalization_pos eta

/-- On the axis the angular profile of the natural entrance profile is the amplitude times the
angular factor, for every `η`. -/
theorem family_f_axis (eta : ℝ) :
    W.axis.natural.profile.family.f (0, eta) = amplitude W eta * factor W eta := by
  change realAmplitude _ _ _ _ _ eta *
    W.axis.natural.profile.family.phi (W.axis.scale * 0, eta) = _
  rw [mul_zero]
  rfl

/-- **The nominal angular profile on the axis.** For every `η`,
`W.f (0, η) = amplitude W η · factor W η`: up to `X = 4 / Λ` the nominal profile is the natural
entrance profile.

Why it matters: the angular profile of the nominal profile on the axis is read off the natural
entrance profile, whose amplitude is explicit.
Proof idea: at `X = 0` the nominal profile equals its seed
(`NominalProfile.Witness.seed_agreement`), the seed equals the natural entrance profile
(`NominalProfile.Controls.seed_initial`), and `family_f_axis` splits the latter. -/
theorem nominal_f_axis (eta : ℝ) : W.f (0, eta) = amplitude W eta * factor W eta := by
  have h0 : (0 : ℝ) ≤ 4 / W.axis.scale := (div_pos (by norm_num) W.axis.scale_pos).le
  calc
    W.f (0, eta) = W.controls.seedF (0, eta) :=
      (W.seed_agreement (p := (0, eta)) le_rfl NominalProfile.Xi_pos.le).1
    _ = W.axis.natural.profile.family.f (0, eta) :=
      (W.controls.seed_initial (p := (0, eta)) h0).1
    _ = _ := family_f_axis W eta

/-- An axis point `(0, η)`, `η ∈ [-1, 1]`, lies in the domain of the natural entrance profile. -/
private theorem axis_mem_domain {eta : ℝ} (heta : eta ∈ Icc (-1 : ℝ) 1) :
    ((0 : ℝ), eta) ∈ NaturalProfile.domain W.axis.scale := by
  change (W.axis.scale * 0, eta) ∈ Ioo (-20 : ℝ) 20 ×ˢ Ioo window.left window.right
  exact Set.mk_mem_prod ⟨by norm_num, by norm_num⟩ (original_interval_interior heta)

/-- **The angular profile is positive on the axis.** For `η ∈ [-1, 1]` the angular profile `f`
of the natural entrance profile satisfies `f (0, η) > 0`.

Why it matters: the swirl coefficient of the base flow on the axis is a positive multiple of
`f (0, η)`, so it is positive and one can divide by it.
Proof idea: the field `positive` of the profile family at the axis point `(0, η)`, which lies in
the domain of the natural entrance profile. -/
theorem family_f_axis_pos {eta : ℝ} (heta : eta ∈ Icc (-1 : ℝ) 1) :
    0 < W.axis.natural.profile.family.f (0, eta) :=
  W.axis.natural.profile.family.positive (0, eta) (axis_mem_domain W heta) (by simp)
    (by norm_num)

/-- **The angular factor is positive on the axis.** For `η ∈ [-1, 1]`, `factor W η > 0`.

Why it matters: the records do not give the value `1` of the factor on the axis; its positivity
is what they give, and it is enough for the sign of the angular velocity.
Proof idea: `f (0, η) = amplitude W η · factor W η` (`family_f_axis`) with `f (0, η) > 0` and a
positive amplitude. -/
theorem factor_pos {eta : ℝ} (heta : eta ∈ Icc (-1 : ℝ) 1) : 0 < factor W eta := by
  have hp := family_f_axis_pos W heta
  rw [family_f_axis] at hp
  exact (mul_pos_iff_of_pos_left (amplitude_pos W eta)).1 hp

end Nominal

/-! ## The transport coefficients and the angular source on the axis -/

section Axis

open NaturalProfile NaturalAxisBridge NaturalEntrance

variable {F : OutgoingProfile.Profile} (W : NominalProfile.Witness F)

/-- **The transport coefficients of the natural entrance profile on the axis.** For
`η ∈ [-1, 1]` the coefficient `transportW` of the radial average and the coefficient
`transportH` of the axial profile at the axis point `(0, η)` are `W∗ (η)` and `H∗ (η)` of (B.1):
on the axis the axial profile and its radial average equal `U∗ (η) = 4 η + j`.

Why it matters: with these two values the angular source on the axis is explicit up to the
logarithmic derivative of the angular profile (`source_axis`).
Proof idea: the fields `U_axis` and `average_axis` of the natural solution give the axial
profile and its radial average on the axis, and the derivative of `4 η + j` along the axis
is `4`. -/
theorem transport_axis {eta : ℝ} (heta : eta ∈ Icc (-1 : ℝ) 1) :
    transportW F.data.h W.axis.natural.profile.family.Ubar (0, eta) =
        NaturalAxisData.W F.data.h W.axis.j eta ∧
      transportH F.data.h W.axis.natural.profile.family.U (0, eta) =
        NaturalAxisData.H F.data.h W.axis.j eta := by
  have hw : eta ∈ Ioo window.left window.right := original_interval_interior heta
  have hnat := W.axis.natural.profile.family.natural
  have hU : W.axis.natural.profile.family.U (0, eta) = NaturalAxisData.U W.axis.j eta :=
    hnat.U_axis eta hw
  have hVval : W.axis.natural.profile.family.Ubar (0, eta) = NaturalAxisData.U W.axis.j eta :=
    hnat.average_axis eta hw
  have hV : partialEta W.axis.natural.profile.family.Ubar (0, eta) = 4 := by
    have hev : (fun η : ℝ ↦ W.axis.natural.profile.family.Ubar (0, η)) =ᶠ[𝓝 eta]
        NaturalAxisData.U W.axis.j := by
      filter_upwards [Ioo_mem_nhds hw.1 hw.2] with η hη
      exact hnat.average_axis η hη
    have hd : HasDerivAt (fun η : ℝ ↦ 4 * η + W.axis.j) 4 eta := by
      simpa using ((hasDerivAt_id eta).const_mul 4).add_const W.axis.j
    have hd' : HasDerivAt (NaturalAxisData.U W.axis.j) 4 eta := hd
    change deriv (fun η : ℝ ↦ W.axis.natural.profile.family.Ubar (0, η)) eta = 4
    rw [hev.deriv_eq]
    exact hd'.deriv
  constructor
  · change 1 - 2 * NaturalAxisData.D F.data.h * eta *
        W.axis.natural.profile.family.Ubar (0, eta) -
      NaturalAxisData.d eta * partialEta W.axis.natural.profile.family.Ubar (0, eta) = _
    rw [hV, hVval]
    unfold NaturalAxisData.W
    ring
  · change NaturalAxisData.D F.data.h * eta +
      NaturalAxisData.d eta * W.axis.natural.profile.family.U (0, eta) = _
    rw [hU]
    rfl

/-- **The angular source of the natural entrance profile on the axis.** For `η ∈ [-1, 1]` the
source `S_q` of (4.9), `NaturalEntrance.Sq`, at the axis point `(0, η)` is
`-W∗ - h (1 - 2 η U∗) - H∗ ∂_η f (0, η) / f (0, η)`. At `η = 0` this is
`3 - h - j ∂_η f (0, 0) / f (0, 0)`.

Why it matters: at `η = 0` it expresses the logarithmic derivative of the angular profile on the
axis through the angular source, which gives `exponent_eq_source`.
Proof idea: at `X = 0` the term of `S_q` with the `X`-derivative of `f` has the factor `X` and
drops out, and `transport_axis` gives the two transport coefficients. -/
theorem source_axis {eta : ℝ} (heta : eta ∈ Icc (-1 : ℝ) 1) :
    Sq F.data.h W.axis.natural.profile.family.f W.axis.natural.profile.family.U
        W.axis.natural.profile.family.Ubar (0, eta) =
      -NaturalAxisData.W F.data.h W.axis.j eta -
        F.data.h * (1 - 2 * eta * NaturalAxisData.U W.axis.j eta) -
        NaturalAxisData.H F.data.h W.axis.j eta *
          (partialEta W.axis.natural.profile.family.f (0, eta) /
            W.axis.natural.profile.family.f (0, eta)) := by
  have hw : eta ∈ Ioo window.left window.right := original_interval_interior heta
  obtain ⟨hW, hH⟩ := transport_axis W heta
  have hU : W.axis.natural.profile.family.U (0, eta) = NaturalAxisData.U W.axis.j eta :=
    W.axis.natural.profile.family.natural.U_axis eta hw
  change -transportW F.data.h W.axis.natural.profile.family.Ubar (0, eta) *
      (1 + (0 : ℝ) * partialY W.axis.natural.profile.family.f (0, eta) /
        W.axis.natural.profile.family.f (0, eta)) -
      F.data.h * (1 - 2 * eta * W.axis.natural.profile.family.U (0, eta)) -
      transportH F.data.h W.axis.natural.profile.family.U (0, eta) *
        (partialEta W.axis.natural.profile.family.f (0, eta) /
          W.axis.natural.profile.family.f (0, eta)) = _
  rw [hW, hH, hU]
  ring

/-- **The lower bound (B.17) of the angular source on the axis.** For `η ∈ [-1, 1]`,
`(19/20) L Λ χ + 5/2 < S_q (0, η)`, with `L = 1 - 2 h η²`, the cutoff `χ` of (B.2) at `η` and
`Λ = W.axis.scale`. This is the field `source_lower` of the record
`NaturalEntrance.EntranceProfile` at the axis point `(0, η)`, which lies in the entrance set.

Why it matters: at `η = 0`, where `L = 1` and `χ = j² / (j² + σ²)`, it is the lower bound for the
number `κ` (`exponent_gt`).
Proof idea: the record states the bound on the entrance set, and the rescaled axis point
`(Λ · 0, η)` lies in it. -/
theorem source_axis_gt {eta : ℝ} (heta : eta ∈ Icc (-1 : ℝ) 1) :
    19 / 20 * NaturalAxisData.L F.data.h eta * W.axis.scale *
        NaturalAxisData.chi F.data.h W.axis.j W.axis.preparation.sigma eta + 5 / 2 <
      Sq F.data.h W.axis.natural.profile.family.f W.axis.natural.profile.family.U
        W.axis.natural.profile.family.Ubar (0, eta) := by
  have hent : rescalePoint W.axis.scale ((0 : ℝ), eta) ∈ entranceSet := by
    change (W.axis.scale * 0, eta) ∈ Icc (0 : ℝ) (41 / 10) ×ˢ Icc (-1 : ℝ) 1
    exact Set.mk_mem_prod ⟨by simp, by norm_num⟩ heta
  exact W.axis.natural.source_lower (0, eta) hent

end Axis

/-! ## The swirl coefficient of the base flow on the axis -/

section Base

variable {F : OutgoingProfile.Profile} {W : NominalProfile.Witness F}
  (H : NominalConeAssembly.Certificate W) {ld : ModulatedProfileAssembly.LoopData W}
  (v : ModulatedProfileAssembly.Witness ld)

/-- The swirl coefficient of order zero of the base flow on the axis, as a function of `η`. -/
def phiAxis (eta : ℝ) : ℝ := (AnnularSlowBase.coefficients H v).phi 0 (0, eta)

/-- **The swirl coefficient of the base flow on the axis, up to the angular factor.** For
`η ∈ [-1, 1]`,
`phiAxis H v η = C · (amplitude W η · factor W η)` with `C = W.axis.normalization`.

Why it matters: the swirl coefficient of the base flow on the axis is the explicit amplitude
times the one factor that the records do not determine.
Proof idea: on the axis the coefficient of order zero of the base flow is `C` times the angular
profile of the modulated profile (`EntranceAlignedBase.modulated_zero_fields`), the modulation
does not change the profile there (the field `fields` of the finite modification), and
`nominal_f_axis`. -/
theorem phiAxis_eq {eta : ℝ} (heta : eta ∈ Icc (-1 : ℝ) 1) :
    phiAxis H v eta = W.axis.normalization * (amplitude W eta * factor W eta) := by
  have hM := v.finiteModification
  have hz := (EntranceAlignedBase.modulated_zero_fields H v (p := (0, eta)) le_rfl
    (abs_le.mpr heta)).1
  have hf : v.profiles.f (0, eta) = W.f (0, eta) :=
    (hM.fields (0, eta) le_rfl (hM.contains heta)
      (Or.inl ((AssembledSlowBase.nominalInner_pos W).le.trans hM.inner))).1
  change (EntranceAlignedBase.modulatedCoefficients H v).phi 0 (0, eta) = _
  rw [hz, hf, nominal_f_axis]

/-- **The swirl coefficient of the base flow is positive on the axis.** For `η ∈ [-1, 1]`,
`phiAxis H v η > 0`. The azimuthal velocity itself vanishes on the axis; this is the
coefficient `φ` of `u_θ = q^(-A) C⁻¹ √(2X) φ`.

Why it matters: the angular velocity of the base flow on the axis is positive, so the number
`α` of `NavierStokesR3.AxisCurl.OriginCurl` is not zero for the base flow.
Proof idea: `phiAxis_eq`, with the normalization, the amplitude and the factor all positive. -/
theorem phiAxis_pos {eta : ℝ} (heta : eta ∈ Icc (-1 : ℝ) 1) : 0 < phiAxis H v eta := by
  rw [phiAxis_eq H v heta]
  exact mul_pos W.axis.normalization_pos (mul_pos (amplitude_pos W eta) (factor_pos W heta))

/-- The swirl coefficient on the axis is a smooth function of `η`. -/
theorem phiAxis_contDiff : ContDiff ℝ ∞ (phiAxis H v) := by
  have h : ContDiff ℝ ∞ fun eta : ℝ ↦ (AnnularSlowBase.coefficients H v).phi 0 ((0 : ℝ), eta) :=
    ((AnnularSlowBase.coefficients_smooth H v).phi 0).comp (contDiff_const.prodMk contDiff_id)
  exact h

/-- At an axis point the cut sum of the swirl coefficients with the power `q^b` is `q^b` times
`phiAxis H v η`: the positive orders vanish on the axis. Here `t < 1`, `z` is the height and
`q`, `η`
are the similarity coordinates of the point. -/
theorem physicalProfile_phi_axis (upper : ℝ) (B : ℕ) (b : ℝ) {t : ℝ} (ht : t < 1) (z : ℝ) :
    physicalProfile (AnnularSlowBase.scales H v upper B) F.data.h b
        (AnnularSlowBase.coefficients H v).phi (t, (0, z)) =
      SimilarityProfile.q F.data.h (t, (0, z)) ^ b *
        phiAxis H v (SimilarityProfile.eta F.data.h (t, (0, z))) := by
  have heta : |SimilarityProfile.eta F.data.h (t, (0, z))| ≤ 1 :=
    (SimilarityCoordinates.coordinateEta_abs_lt_one (a := 2 * F.data.h)
      (by linarith [F.data.h_pos]) (by linarith [F.data.h_lt_half]) (p := (1 - t, z))
      (sub_pos.mpr ht)).le
  have hs := BaseResidual.slowSum_eq_leading_of_positive_zero
    (AnnularSlowBase.scales H v upper B) F.data.h (SimilarityProfile.q F.data.h (t, (0, z)))
    (f := (AnnularSlowBase.coefficients H v).phi)
    (w := (0, SimilarityProfile.eta F.data.h (t, (0, z))))
    (fun j hj ↦ (EntranceAlignedBase.modulated_positive_axis H v hj heta).1)
  have hchart : physicalChart F.data.h (t, (0, z)) =
      (SimilarityProfile.q F.data.h (t, (0, z)),
        ((0 : ℝ), SimilarityProfile.eta F.data.h (t, (0, z)))) := by
    rw [physicalChart_eq]
    simp [SimilarityProfile.inner, SimilarityProfile.X]
  unfold physicalProfile
  rw [hchart, hs, smul_eq_mul]
  rfl

/-! ## The angular velocity on the axis -/

/-- The angular velocity of the base flow at the axis point of height `z` at time `t`: minus the
`s`-derivative of the swirl potential there (`s = r² / 2`). -/
def angularVelocity (upper : ℝ) (B : ℕ) (t z : ℝ) : ℝ :=
  -AxisymmetricFields.partialS
    (swirlPotential (AnnularSlowBase.scales H v upper B) F.data.h W.axis.normalization
      (AnnularSlowBase.coefficients H v)) (t, (0, z))

/-- Before time one the stream factor and the swirl potential of the base flow are
differentiable at every profile point. -/
private theorem differentiableAt_potentials (upper : ℝ) (B : ℕ) {t : ℝ} (ht : t < 1) (x : ℝ^3) :
    DifferentiableAt ℝ
        (streamFactor (AnnularSlowBase.scales H v upper B) F.data.h W.axis.normalization
          (AnnularSlowBase.coefficients H v)) (AxisymmetricFields.profilePoint t x) ∧
      DifferentiableAt ℝ
        (swirlPotential (AnnularSlowBase.scales H v upper B) F.data.h W.axis.normalization
          (AnnularSlowBase.coefficients H v)) (AxisymmetricFields.profilePoint t x) := by
  have hp : (AxisymmetricFields.profilePoint t x).1 < 1 := ht
  exact ⟨(physicalProfile_smoothAt (AnnularSlowBase.scales_strictMono H v upper B)
      F.data.h_pos F.data.h_lt_half
      (bundleComponent_smooth (AnnularSlowBase.coefficients_smooth H v) W.axis.normalization 0)
      (-CoordinateAlgebra.A F.data.h) hp).differentiableAt (by simp),
    (physicalProfile_smoothAt (AnnularSlowBase.scales_strictMono H v upper B)
      F.data.h_pos F.data.h_lt_half
      (bundleComponent_smooth (AnnularSlowBase.coefficients_smooth H v) W.axis.normalization 1)
      (1 / 2 - CoordinateAlgebra.A F.data.h) hp).differentiableAt (by simp)⟩

/-- At a point `x` of the plane `x₁ = 0`, at a time `t < 1`, the second component of the base
velocity is `x₀` times minus the `s`-derivative of the swirl potential at the profile point of
`x`. On the axis minus this derivative is `angularVelocity`. -/
theorem velocity_one_eq (upper : ℝ) (B : ℕ) {t : ℝ} (ht : t < 1) (x : ℝ^3) (hx : x 1 = 0) :
    AnnularSlowBase.velocity H v upper B (t, x) 1 =
      x 0 * -AxisymmetricFields.partialS
        (swirlPotential (AnnularSlowBase.scales H v upper B) F.data.h W.axis.normalization
          (AnnularSlowBase.coefficients H v)) (AxisymmetricFields.profilePoint t x) := by
  obtain ⟨hH, hK⟩ := differentiableAt_potentials H v upper B ht x
  change AxisymmetricFields.velocity
    (streamFactor (AnnularSlowBase.scales H v upper B) F.data.h W.axis.normalization
      (AnnularSlowBase.coefficients H v))
    (swirlPotential (AnnularSlowBase.scales H v upper B) F.data.h W.axis.normalization
      (AnnularSlowBase.coefficients H v)) (t, x) 1 = _
  rw [AxisymmetricFields.velocity_one _ _ t x hH hK, hx]
  ring

/-- At a point `x` of the plane `x₀ = 0`, at a time `t < 1`, the first component of the base
velocity is `x₁` times the `s`-derivative of the swirl potential at the profile point of `x`. -/
theorem velocity_zero_eq (upper : ℝ) (B : ℕ) {t : ℝ} (ht : t < 1) (x : ℝ^3) (hx : x 0 = 0) :
    AnnularSlowBase.velocity H v upper B (t, x) 0 =
      x 1 * AxisymmetricFields.partialS
        (swirlPotential (AnnularSlowBase.scales H v upper B) F.data.h W.axis.normalization
          (AnnularSlowBase.coefficients H v)) (AxisymmetricFields.profilePoint t x) := by
  obtain ⟨hH, hK⟩ := differentiableAt_potentials H v upper B ht x
  change AxisymmetricFields.velocity
    (streamFactor (AnnularSlowBase.scales H v upper B) F.data.h W.axis.normalization
      (AnnularSlowBase.coefficients H v))
    (swirlPotential (AnnularSlowBase.scales H v upper B) F.data.h W.axis.normalization
      (AnnularSlowBase.coefficients H v)) (t, x) 0 = _
  rw [AxisymmetricFields.velocity_zero _ _ t x hH hK, hx]
  ring

/-- **The angular velocity of the base flow on the axis.** For `t < 1` and every height `z`,
`angularVelocity H v upper B t z = C⁻¹ q^(-A - 1/2) phiAxis H v η`, where `q` and `η` are the
similarity coordinates of the axis point, `A = 1/2 + h` and `C = W.axis.normalization`.

Why it matters: the angular velocity of the base flow on the axis is a power of the similarity
scale times the swirl coefficient of order zero, with no contribution of the higher orders.
Proof idea: the `s`-derivative of the swirl potential is `-C⁻¹` times the cut sum of the swirl
coefficients with the power `q^(-A - 1/2)` (`SlowBorelBase.partialS_swirlPotential`), and on the
axis only the order zero remains (`physicalProfile_phi_axis`). -/
theorem angularVelocity_eq (upper : ℝ) (B : ℕ) {t : ℝ} (ht : t < 1) (z : ℝ) :
    angularVelocity H v upper B t z =
      W.axis.normalization⁻¹ *
        (SimilarityProfile.q F.data.h (t, (0, z)) ^ (-CoordinateAlgebra.A F.data.h - 1 / 2) *
          phiAxis H v (SimilarityProfile.eta F.data.h (t, (0, z)))) := by
  unfold angularVelocity
  rw [partialS_swirlPotential (AnnularSlowBase.scales_strictMono H v upper B) F.data.h_pos
    F.data.h_lt_half (AnnularSlowBase.coefficients_smooth H v) W.axis.normalization
    (p := (t, (0, z))) ht, physicalProfile_phi_axis H v upper B _ ht z]
  ring

/-- **The angular velocity at the origin.** For `t < 1`,
`angularVelocity H v upper B t 0 = C⁻¹ (1 - t)^(-A - 1/2) phiAxis H v 0`.

Why it matters: with `A = 1/2 + h` this is the rate `(1 - t)^(-(1 + h))` at which the core of
the base flow spins up, the first formula of `NavierStokesR3.AxisCurl.OriginCurl`.
Proof idea: `angularVelocity_eq` at `z = 0`, where the similarity scale is `1 - t` and the
similarity angle is `0`. -/
theorem angularVelocity_zero (upper : ℝ) (B : ℕ) {t : ℝ} (ht : t < 1) :
    angularVelocity H v upper B t 0 =
      W.axis.normalization⁻¹ *
        ((1 - t) ^ (-CoordinateAlgebra.A F.data.h - 1 / 2) * phiAxis H v 0) := by
  have hq : SimilarityProfile.q F.data.h (t, (0, 0)) = 1 - t :=
    NaturalCore.physicalQ_at_zero_z F.data.h_pos F.data.h_lt_half ht 0
  have he : SimilarityProfile.eta F.data.h (t, (0, 0)) = 0 :=
    NaturalCore.physicalEta_at_zero_z F.data.h t 0
  rw [angularVelocity_eq H v upper B ht 0, hq, he]

/-- **The core of the base flow rotates.** For `t < 1` the angular velocity of the base flow at
the origin is positive.

Why it matters: the vertical vorticity of the base flow at the origin does not vanish, which the
statements on multiples of the flow need.
Proof idea: `angularVelocity_zero` and `phiAxis_pos` at `η = 0`. -/
theorem angularVelocity_zero_pos (upper : ℝ) (B : ℕ) {t : ℝ} (ht : t < 1) :
    0 < angularVelocity H v upper B t 0 := by
  rw [angularVelocity_zero H v upper B ht]
  exact mul_pos (inv_pos.2 W.axis.normalization_pos)
    (mul_pos (Real.rpow_pos_of_pos (sub_pos.2 ht) _)
      (phiAxis_pos H v ⟨by norm_num, by norm_num⟩))

/-- **The axial derivative of the angular velocity at the origin.** For `t < 1` the function
`z ↦ angularVelocity H v upper B t z` has at `z = 0` the derivative
`C⁻¹ (1 - t)^(-3/2) φ' (0)`, where `φ = phiAxis H v`.

Why it matters: the axial velocity carries the angular velocity along the axis, and this
derivative is the term that enters the curl of the advection term at the origin.
Proof idea: differentiate the formula of `angularVelocity_eq` at `z = 0`. There the derivative
of the similarity scale in `z` vanishes and the similarity angle has the derivative
`(1 - t)^(-(1/2 - h))`, and `(1 - t)^(-(1 + h)) (1 - t)^(-(1/2 - h)) = (1 - t)^(-3/2)`. -/
theorem angularVelocity_hasDerivAt (upper : ℝ) (B : ℕ) {t : ℝ} (ht : t < 1) :
    HasDerivAt (fun z ↦ angularVelocity H v upper B t z)
      (W.axis.normalization⁻¹ * ((1 - t) ^ (-(3 / 2 : ℝ)) * deriv (phiAxis H v) 0)) 0 := by
  have hh := F.data.h_pos
  have hh1 := F.data.h_lt_half
  have ha : 0 < 2 * F.data.h := by linarith
  have ha1 : 2 * F.data.h < 1 := by linarith
  have hτ : 0 < 1 - t := sub_pos.2 ht
  -- At `z = 0` the similarity angle is `0` and the similarity scale is `1 - t`.
  have hE0 : SimilarityCoordinates.coordinateEta (2 * F.data.h) (1 - t, 0) = 0 :=
    NaturalCore.physicalEta_at_zero_z F.data.h t 0
  have hQ0 : SimilarityCoordinates.coordinateQ (2 * F.data.h) (1 - t, 0) = 1 - t :=
    NaturalCore.physicalQ_at_zero_z hh hh1 ht 0
  have hQne : SimilarityCoordinates.coordinateQ (2 * F.data.h) (1 - t, 0) ≠ 0 := by
    rw [hQ0]
    exact hτ.ne'
  -- The derivatives in `z` at `z = 0`: zero for the scale, `(1 - t)^(-(1/2 - h))` for the angle.
  have hQ : HasDerivAt
      (fun z : ℝ ↦ SimilarityCoordinates.coordinateQ (2 * F.data.h) (1 - t, z)) 0 0 := by
    have h := SimilarityCoordinates.coordinateQ_hasDerivAt_z_L (z := 0) ha ha1 hτ
    rw [hE0] at h
    simpa using h
  have hE : HasDerivAt
      (fun z : ℝ ↦ SimilarityCoordinates.coordinateEta (2 * F.data.h) (1 - t, z))
      (((1 - t) ^ ((1 - 2 * F.data.h) / 2))⁻¹) 0 := by
    have h := SimilarityCoordinates.coordinateEta_hasDerivAt_z_L (z := 0) ha ha1 hτ
    rw [hE0, hQ0] at h
    simpa using h
  -- So the power of the scale has derivative zero, and `φ` is differentiated along the angle.
  have hb : HasDerivAt
      (fun z : ℝ ↦ SimilarityCoordinates.coordinateQ (2 * F.data.h) (1 - t, z) ^
        (-CoordinateAlgebra.A F.data.h - 1 / 2)) 0 0 := by
    have h := hQ.rpow_const (p := -CoordinateAlgebra.A F.data.h - 1 / 2) (Or.inl hQne)
    simpa using h
  have htr : HasDerivAt (phiAxis H v) (deriv (phiAxis H v) 0)
      (SimilarityCoordinates.coordinateEta (2 * F.data.h) (1 - t, 0)) := by
    rw [hE0]
    exact ((phiAxis_contDiff H v).differentiable (by simp) 0).hasDerivAt
  -- The product rule; the powers of `1 - t` combine to `(1 - t)^(-3/2)`.
  have hfinal := ((hb.fun_mul (htr.comp (0 : ℝ) hE)).const_mul W.axis.normalization⁻¹)
  have hpow : (1 - t) ^ (-CoordinateAlgebra.A F.data.h - 1 / 2) *
      ((1 - t) ^ ((1 - 2 * F.data.h) / 2))⁻¹ = (1 - t) ^ (-(3 / 2 : ℝ)) := by
    have hA : CoordinateAlgebra.A F.data.h = 1 / 2 + F.data.h := rfl
    rw [← Real.rpow_neg hτ.le, ← Real.rpow_add hτ, hA]
    congr 1
    ring
  refine (hfinal.congr_deriv ?_).congr_of_eventuallyEq
    (Eventually.of_forall fun z ↦ angularVelocity_eq H v upper B ht z)
  change W.axis.normalization⁻¹ * (0 * _ +
    SimilarityCoordinates.coordinateQ (2 * F.data.h) (1 - t, 0) ^
      (-CoordinateAlgebra.A F.data.h - 1 / 2) *
      (deriv (phiAxis H v) 0 * ((1 - t) ^ ((1 - 2 * F.data.h) / 2))⁻¹)) = _
  rw [hQ0, ← hpow]
  ring

/-! ## The horizontal derivatives of the base velocity at an axis point -/

/-- **The base velocity is smooth in space before time one.** For `t < 1` the spatial slice
`y ↦ u_B (t, y)` of the base velocity is smooth at every point (`AnnularSlowBase.velocity_smooth`
on the open set `t < 1`).

Why it matters: the derivatives along coordinate lines of this file are then entries of the
derivative in space, the form in which the residual uses them.
Proof idea: the base velocity is smooth on the open set `t < 1` of space-time, and a slice of a
smooth function is smooth. -/
theorem base_contDiffAt (upper : ℝ) (B : ℕ) {t : ℝ} (ht : t < 1) (x : ℝ^3) :
    ContDiffAt ℝ ∞ (fun y : ℝ^3 ↦ AnnularSlowBase.velocity H v upper B (t, y)) x := by
  have hs : ContDiffAt ℝ ∞ (AnnularSlowBase.velocity H v upper B) (t, x) :=
    (AnnularSlowBase.velocity_smooth H v upper B).contDiffAt
      (BaseResidual.past_isOpen.mem_nhds ⟨ht, mem_univ _⟩)
  exact hs.comp x (contDiffAt_const.prodMk contDiffAt_id)

/-- For a map `f` of `ℝ³` that is differentiable at `x`, the component `i` of `f` along the line
`s ↦ x + s e` has at `s = 0` the derivative `(Df (x) e)ᵢ`. -/
private theorem hasDerivAt_line {f : ℝ^3 → ℝ^3} {x : ℝ^3} (hf : DifferentiableAt ℝ f x)
    (e : ℝ^3) (i : Fin 3) :
    HasDerivAt (fun s : ℝ ↦ f (x + s • e) i) (fderiv ℝ f x e i) 0 := by
  have hγ : HasDerivAt (fun s : ℝ ↦ x + s • e) e 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add x
  have hf' : HasFDerivAt f (fderiv ℝ f x) (x + (0 : ℝ) • e) := by
    simpa using hf.hasFDerivAt
  exact (PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) i).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
    (hf'.comp_hasDerivAt (0 : ℝ) hγ)

/-- At a time `t < 1` the `s`-derivative of the swirl potential of the base flow is continuous
along every line `s ↦ x + s e`, at `s = 0`. -/
private theorem continuousAt_partialS (upper : ℝ) (B : ℕ) {t : ℝ} (ht : t < 1) (x e : ℝ^3) :
    ContinuousAt (fun s : ℝ ↦ AxisymmetricFields.partialS
      (swirlPotential (AnnularSlowBase.scales H v upper B) F.data.h W.axis.normalization
        (AnnularSlowBase.coefficients H v))
      (AxisymmetricFields.profilePoint t (x + s • e))) 0 := by
  have hpath : Continuous fun s : ℝ ↦ AxisymmetricFields.profilePoint t (x + s • e) :=
    (AxisymmetricFields.contDiff_profilePoint_slice t (n := 0)).continuous.comp
      (continuous_const.add (continuous_id.smul continuous_const))
  have hK : ContDiffAt ℝ ∞
      (swirlPotential (AnnularSlowBase.scales H v upper B) F.data.h W.axis.normalization
        (AnnularSlowBase.coefficients H v))
      (AxisymmetricFields.profilePoint t (x + (0 : ℝ) • e)) :=
    physicalProfile_smoothAt (AnnularSlowBase.scales_strictMono H v upper B) F.data.h_pos
      F.data.h_lt_half
      (bundleComponent_smooth (AnnularSlowBase.coefficients_smooth H v) W.axis.normalization 1)
      (1 / 2 - CoordinateAlgebra.A F.data.h) ht
  have h1 : ContinuousAt (fun p ↦ AxisymmetricFields.partialS
      (swirlPotential (AnnularSlowBase.scales H v upper B) F.data.h W.axis.normalization
        (AnnularSlowBase.coefficients H v)) p)
      (AxisymmetricFields.profilePoint t (x + (0 : ℝ) • e)) :=
    (hK.fderiv_right (m := ∞) (by simp)).continuousAt.clm_apply continuousAt_const
  exact ContinuousAt.comp (f := fun s : ℝ ↦ AxisymmetricFields.profilePoint t (x + s • e))
    (x := (0 : ℝ)) h1 hpath.continuousAt

/-- An axis point has the profile point `(t, (0, x₂))`. -/
private theorem profilePoint_axis (t : ℝ) {x : ℝ^3} (hx0 : x 0 = 0) (hx1 : x 1 = 0)
    (e : ℝ^3) : AxisymmetricFields.profilePoint t (x + (0 : ℝ) • e) = (t, (0, x 2)) := by
  simp [AxisymmetricFields.profilePoint, AxisymmetricFields.radialEnergy, hx0, hx1]

/-- **The angular velocity is a derivative of the base velocity.** At an axis point `x` and a
time `t < 1`, the second component of the base velocity along the line `s ↦ x + s e₀` has at
`s = 0` the derivative `angularVelocity H v upper B t x₂`.

Why it matters: this identifies `angularVelocity` with the entry `∂₀ u₁` of the gradient of the
base velocity on the axis.
Proof idea: on the line the component is `s` times a function that is continuous at `s = 0`
(`velocity_one_eq`), and such a product has the value of the function as its derivative at
`0`. No differentiability of the velocity is used. -/
theorem hasDerivAt_velocity_one (upper : ℝ) (B : ℕ) {t : ℝ} (ht : t < 1) {x : ℝ^3}
    (hx0 : x 0 = 0) (hx1 : x 1 = 0) :
    HasDerivAt (fun s : ℝ ↦ AnnularSlowBase.velocity H v upper B
        (t, x + s • ProblemStatement.coordinateVector 0) 1)
      (angularVelocity H v upper B t (x 2)) 0 := by
  have hg := (continuousAt_partialS H v upper B ht x (ProblemStatement.coordinateVector 0)).neg
  have hfun : (fun s : ℝ ↦ AnnularSlowBase.velocity H v upper B
      (t, x + s • ProblemStatement.coordinateVector 0) 1) =
      fun s ↦ s * -AxisymmetricFields.partialS
        (swirlPotential (AnnularSlowBase.scales H v upper B) F.data.h W.axis.normalization
          (AnnularSlowBase.coefficients H v))
        (AxisymmetricFields.profilePoint t (x + s • ProblemStatement.coordinateVector 0)) := by
    funext s
    have h1 : (x + s • ProblemStatement.coordinateVector 0) 1 = 0 := by
      simp [ProblemStatement.coordinateVector, hx1]
    have h0 : (x + s • ProblemStatement.coordinateVector 0) 0 = s := by
      simp [ProblemStatement.coordinateVector, hx0]
    rw [velocity_one_eq H v upper B ht _ h1, h0]
  have hval : -AxisymmetricFields.partialS
      (swirlPotential (AnnularSlowBase.scales H v upper B) F.data.h W.axis.normalization
        (AnnularSlowBase.coefficients H v))
      (AxisymmetricFields.profilePoint t
        (x + (0 : ℝ) • ProblemStatement.coordinateVector 0)) =
      angularVelocity H v upper B t (x 2) := by
    rw [profilePoint_axis t hx0 hx1]
    rfl
  rw [hfun, ← hval]
  exact
    WaveEquation.SmallData.Classical.LocalPower.LowerPower.hasDerivAt_time_mul_of_continuousAt hg

/-- At an axis point `x` and a time `t < 1`, the first component of the base velocity along the
line `s ↦ x + s e₁` has at `s = 0` the derivative `-angularVelocity H v upper B t x₂`.

Why it matters: this is the entry `∂₁ u₀ = -Ω` of the gradient of the base velocity on the
axis; with `hasDerivAt_velocity_one` the horizontal part of the gradient contains the rotation
by `Ω`.
Proof idea: as for `hasDerivAt_velocity_one`, with `velocity_zero_eq`. -/
theorem hasDerivAt_velocity_zero (upper : ℝ) (B : ℕ) {t : ℝ} (ht : t < 1) {x : ℝ^3}
    (hx0 : x 0 = 0) (hx1 : x 1 = 0) :
    HasDerivAt (fun s : ℝ ↦ AnnularSlowBase.velocity H v upper B
        (t, x + s • ProblemStatement.coordinateVector 1) 0)
      (-angularVelocity H v upper B t (x 2)) 0 := by
  have hg := continuousAt_partialS H v upper B ht x (ProblemStatement.coordinateVector 1)
  have hfun : (fun s : ℝ ↦ AnnularSlowBase.velocity H v upper B
      (t, x + s • ProblemStatement.coordinateVector 1) 0) =
      fun s ↦ s * AxisymmetricFields.partialS
        (swirlPotential (AnnularSlowBase.scales H v upper B) F.data.h W.axis.normalization
          (AnnularSlowBase.coefficients H v))
        (AxisymmetricFields.profilePoint t (x + s • ProblemStatement.coordinateVector 1)) := by
    funext s
    have h0 : (x + s • ProblemStatement.coordinateVector 1) 0 = 0 := by
      simp [ProblemStatement.coordinateVector, hx0]
    have h1 : (x + s • ProblemStatement.coordinateVector 1) 1 = s := by
      simp [ProblemStatement.coordinateVector, hx1]
    rw [velocity_zero_eq H v upper B ht _ h0, h1]
  have hval : AxisymmetricFields.partialS
      (swirlPotential (AnnularSlowBase.scales H v upper B) F.data.h W.axis.normalization
        (AnnularSlowBase.coefficients H v))
      (AxisymmetricFields.profilePoint t
        (x + (0 : ℝ) • ProblemStatement.coordinateVector 1)) =
      -angularVelocity H v upper B t (x 2) := by
    rw [profilePoint_axis t hx0 hx1, angularVelocity, neg_neg]
  rw [hfun, ← hval]
  exact
    WaveEquation.SmallData.Classical.LocalPower.LowerPower.hasDerivAt_time_mul_of_continuousAt hg

/-- **The rotation part of the Jacobian of the base velocity on the axis.** At an axis point `x`
and a time `t < 1`: `∂₀ u₁ = Ω` and `∂₁ u₀ = -Ω`, with `Ω = angularVelocity H v upper B t x₂`.

Why it matters: these are the two off-diagonal entries of the derivative in space that
`NavierStokesR3.AxisCurl.curlZ_advection_axis` asks along the axis.
Proof idea: the base velocity is differentiable in space (`base_contDiffAt`), so an entry of its
derivative is the derivative of a component along a coordinate line
(`hasDerivAt_velocity_one`, `hasDerivAt_velocity_zero`). -/
theorem spatialDerivative_axis (upper : ℝ) (B : ℕ) {t : ℝ} (ht : t < 1) {x : ℝ^3}
    (hx0 : x 0 = 0) (hx1 : x 1 = 0) :
    ProblemStatement.spatialDerivative (AnnularSlowBase.velocity H v upper B) t x
        (ProblemStatement.coordinateVector 0) 1 = angularVelocity H v upper B t (x 2) ∧
      ProblemStatement.spatialDerivative (AnnularSlowBase.velocity H v upper B) t x
        (ProblemStatement.coordinateVector 1) 0 = -angularVelocity H v upper B t (x 2) := by
  have hdiff : DifferentiableAt ℝ
      (fun y : ℝ^3 ↦ AnnularSlowBase.velocity H v upper B (t, y)) x :=
    (base_contDiffAt H v upper B ht x).differentiableAt (by simp)
  exact ⟨(hasDerivAt_line hdiff (ProblemStatement.coordinateVector 0) 1).unique
      (hasDerivAt_velocity_one H v upper B ht hx0 hx1),
    (hasDerivAt_line hdiff (ProblemStatement.coordinateVector 1) 0).unique
      (hasDerivAt_velocity_zero H v upper B ht hx0 hx1)⟩

/-- **The vertical vorticity of the base flow on the axis.** At an axis point `x` and a time
`t < 1`, `∂₀ u₁ - ∂₁ u₀ = 2 Ω`, with `Ω = angularVelocity H v upper B t x₂`.

Why it matters: at the origin this is the vertical curl of the base velocity
(`NavierStokes.CoreCurl.curlZ_velocity`), which blows up like `(1 - t)^(-(1 + h))`.
Proof idea: subtract the two entries of `spatialDerivative_axis`. -/
theorem vorticity_axis (upper : ℝ) (B : ℕ) {t : ℝ} (ht : t < 1) {x : ℝ^3}
    (hx0 : x 0 = 0) (hx1 : x 1 = 0) :
    ProblemStatement.spatialDerivative (AnnularSlowBase.velocity H v upper B) t x
        (ProblemStatement.coordinateVector 0) 1 -
      ProblemStatement.spatialDerivative (AnnularSlowBase.velocity H v upper B) t x
        (ProblemStatement.coordinateVector 1) 0 = 2 * angularVelocity H v upper B t (x 2) := by
  obtain ⟨h1, h2⟩ := spatialDerivative_axis H v upper B ht hx0 hx1
  rw [h1, h2]
  ring

/-! ## The combination in the vorticity balance at the origin -/

/-- The number `κ = 4 - j · φ' (0) / φ (0)`, with `φ = phiAxis H v`: four minus the axis amplitude
`j` times the logarithmic derivative of the swirl coefficient on the axis at `η = 0`. It is the
exponent in the solutions `(c - 1) / c ∝ (1 - t)^(-κ)` of the amplitude equation
`(1 - t) c' = κ (c² - c)` of a multiple `c(t) u` of a flow with the vorticity of the base flow at
the origin. -/
def exponent : ℝ := 4 - W.axis.j * (deriv (phiAxis H v) 0 / phiAxis H v 0)

/-- **The advection of the angular velocity at the origin.** For `t < 1`, with `u_z` the axial
component of the base velocity at the origin, `Ω (z)` the angular velocity on the axis and
`4 / (1 - t)` in the place of the axial strain of the base flow at the origin:
`u_z · Ω' (0) - (4 / (1 - t)) · Ω (0) = -κ · Ω (0) / (1 - t)`, with `κ = exponent H v`. The
identity does not test the number `4`, which also enters the definition of `κ`; that the axial
strain is `4 / (1 - t)` is `NavierStokes.OriginStrain.spatialDerivative_base_axis`.

Why it matters: the left side is, up to the factor `2`, the vertical curl of the advection term
of the base flow at the origin (`NavierStokes.CoreCurl.curlZ_advection`). So `κ` is minus
`(1 - t)` times the ratio of that curl to the vertical curl of the velocity.
Proof idea: insert the axial velocity `j (1 - t)^(-(1/2 + h))` at the origin
(`AnnularSlowBase.origin`), the angular velocity (`angularVelocity_zero`) and its derivative
(`angularVelocity_hasDerivAt`), and compare the powers of `1 - t`. -/
theorem advection_identity (upper : ℝ) (B : ℕ) {t : ℝ} (ht : t < 1) :
    AnnularSlowBase.velocity H v upper B (t, 0) 2 *
          deriv (fun z ↦ angularVelocity H v upper B t z) 0 -
        4 / (1 - t) * angularVelocity H v upper B t 0 =
      -exponent H v * angularVelocity H v upper B t 0 / (1 - t) := by
  have hτ : 0 < 1 - t := sub_pos.2 ht
  have hd := (angularVelocity_hasDerivAt H v upper B ht).deriv
  have hu : AnnularSlowBase.velocity H v upper B (t, 0) 2 =
      (1 - t) ^ (-CoordinateAlgebra.A F.data.h) * W.axis.j := by
    rw [AnnularSlowBase.origin H v upper B ht]
    simp [ProblemStatement.coordinateVector]
  have h0 : phiAxis H v 0 ≠ 0 := (phiAxis_pos H v ⟨by norm_num, by norm_num⟩).ne'
  have hpow : (1 - t) ^ (-CoordinateAlgebra.A F.data.h) * (1 - t) ^ (-(3 / 2 : ℝ)) =
      (1 - t) ^ (-CoordinateAlgebra.A F.data.h - 1 / 2) / (1 - t) := by
    rw [← Real.rpow_add hτ, eq_div_iff hτ.ne', ← Real.rpow_add_one hτ.ne']
    congr 1
    ring
  obtain ⟨r, hr⟩ : ∃ r : ℝ, deriv (phiAxis H v) 0 = r * phiAxis H v 0 :=
    ⟨deriv (phiAxis H v) 0 / phiAxis H v 0, (div_mul_cancel₀ _ h0).symm⟩
  rw [hd, hu, angularVelocity_zero H v upper B ht]
  unfold exponent
  rw [hr, mul_div_cancel_right₀ _ h0]
  linear_combination (W.axis.j * W.axis.normalization⁻¹ * r * phiAxis H v 0) * hpow

/-- At `η = 0` the gradient `ζ∗` of (B.3) is `-j / (j² + σ²)`. -/
theorem realGradient_zero (h j σ : ℝ) : realGradient h j σ 0 = -j / (j ^ 2 + σ ^ 2) := by
  have hL : NaturalAxisData.L h 0 = 1 := by simp [NaturalAxisData.L]
  have hH : NaturalAxisData.H h j 0 = j := by
    simp [NaturalAxisData.H, NaturalAxisData.d, NaturalAxisData.U]
  rw [realGradient, hL, hH]
  ring

/-- **The number `κ` in terms of the angular factor.**
`κ = 4 + Λ j² / (j² + σ²) - j · factor' (0) / factor (0)`, with `Λ = W.axis.scale`,
`j = W.axis.j` and `σ = W.axis.preparation.sigma`. The last term is the part that the records of
the library do not determine; it vanishes when the factor is `1` on the axis, as in
Proposition B.2 of the paper.

Why it matters: it separates the value `4 + Λ j² / (j² + σ²)` that the axis data of the paper
give from the one term that the records leave open.
Proof idea: near `η = 0`, `φ (η) = C · amplitude W η · factor W η` (`phiAxis_eq`). The
logarithmic derivative of the amplitude at `0` is `Λ ζ∗ (0) = -Λ j / (j² + σ²)`
(`realGradient_zero`), and that of the product is the sum. -/
theorem exponent_eq :
    exponent H v =
      4 + W.axis.scale * W.axis.j ^ 2 / (W.axis.j ^ 2 + W.axis.preparation.sigma ^ 2) -
        W.axis.j * (deriv (factor W) 0 / factor W 0) := by
  have hC := W.axis.normalization_pos
  have h0mem : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hw : (0 : ℝ) ∈ window.interval := by
    have h := original_interval_interior h0mem
    exact ⟨h.1.le, h.2.le⟩
  -- The amplitude has the logarithmic derivative `Λ ζ∗ (0)` at `η = 0`.
  have hra : HasDerivAt (amplitude W)
      (W.axis.scale * realGradient F.data.h W.axis.j W.axis.preparation.sigma 0 *
        amplitude W 0) 0 :=
    W.axis.preparation.inputs.realAmplitude_hasDerivAt W.axis.scale W.axis.normalization hw
  have hnear : Ioo (-1 : ℝ) 1 ∈ 𝓝 (0 : ℝ) := Ioo_mem_nhds (by norm_num) (by norm_num)
  have ha0 := amplitude_pos W 0
  have hf0 := factor_pos W h0mem
  have htd : HasDerivAt (phiAxis H v) (deriv (phiAxis H v) 0) 0 :=
    ((phiAxis_contDiff H v).differentiable (by simp) 0).hasDerivAt
  -- Near `η = 0` the factor is `φ / (C · amplitude)`, so it is differentiable at `0`.
  have hfac : factor W =ᶠ[𝓝 0]
      fun eta ↦ phiAxis H v eta / (W.axis.normalization * amplitude W eta) := by
    filter_upwards [hnear] with eta heta
    rw [phiAxis_eq H v (Ioo_subset_Icc_self heta),
      eq_div_iff (mul_pos hC (amplitude_pos W eta)).ne']
    ring
  have hφ : DifferentiableAt ℝ (factor W) 0 :=
    ((htd.fun_div (hra.const_mul W.axis.normalization)
      (mul_pos hC ha0).ne').congr_of_eventuallyEq hfac).differentiableAt
  -- The derivative of `φ = C · amplitude · factor` at `0`, by the product rule.
  have htr : phiAxis H v =ᶠ[𝓝 0]
      fun eta ↦ W.axis.normalization * (amplitude W eta * factor W eta) := by
    filter_upwards [hnear] with eta heta using phiAxis_eq H v (Ioo_subset_Icc_self heta)
  have hderiv : deriv (phiAxis H v) 0 =
      W.axis.normalization *
        (W.axis.scale * realGradient F.data.h W.axis.j W.axis.preparation.sigma 0 *
            amplitude W 0 * factor W 0 + amplitude W 0 * deriv (factor W) 0) :=
    (((hra.fun_mul hφ.hasDerivAt).const_mul W.axis.normalization).congr_of_eventuallyEq
      htr).deriv
  have hval : phiAxis H v 0 = W.axis.normalization * (amplitude W 0 * factor W 0) :=
    phiAxis_eq H v h0mem
  -- So the logarithmic derivative of `φ` is `Λ ζ∗ (0)` plus that of the factor.
  have hq : deriv (phiAxis H v) 0 / phiAxis H v 0 =
      W.axis.scale * realGradient F.data.h W.axis.j W.axis.preparation.sigma 0 +
        deriv (factor W) 0 / factor W 0 := by
    have h1 : deriv (factor W) 0 / factor W 0 * factor W 0 = deriv (factor W) 0 :=
      div_mul_cancel₀ _ hf0.ne'
    rw [hderiv, hval, div_eq_iff (mul_pos hC (mul_pos ha0 hf0)).ne']
    linear_combination (-(W.axis.normalization * amplitude W 0)) * h1
  unfold exponent
  rw [hq, realGradient_zero]
  ring

/-- At `η = 0` the swirl coefficient of the base flow on the axis has the logarithmic derivative
of the angular profile `f` of the natural entrance profile:
`φ' (0) / φ (0) = ∂_η f (0, 0) / f (0, 0)`, because `φ (η) = C f (0, η)` for `η ∈ [-1, 1]`. -/
theorem phiAxis_logDeriv :
    deriv (phiAxis H v) 0 / phiAxis H v 0 =
      NaturalAxisBridge.partialEta W.axis.natural.profile.family.f (0, 0) /
        W.axis.natural.profile.family.f (0, 0) := by
  have hC := W.axis.normalization_pos
  have htr : phiAxis H v =ᶠ[𝓝 0]
      fun η ↦ W.axis.normalization * W.axis.natural.profile.family.f (0, η) := by
    filter_upwards [Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1)]
      with η hη
    rw [phiAxis_eq H v (Ioo_subset_Icc_self hη), family_f_axis]
  have hval : phiAxis H v 0 =
      W.axis.normalization * W.axis.natural.profile.family.f (0, 0) := htr.eq_of_nhds
  have hder : deriv (phiAxis H v) 0 = W.axis.normalization *
      NaturalAxisBridge.partialEta W.axis.natural.profile.family.f (0, 0) := by
    rw [htr.deriv_eq]
    exact deriv_const_mul_field _
  rw [hder, hval, mul_div_mul_left _ _ hC.ne']

/-- **The number `κ` and the angular source.** `κ = 1 + h + S_q (0, 0)`, with `h` the exponent of
the profile and `S_q` the angular source (4.9) of the natural entrance profile
(`NaturalEntrance.Sq`), at the point `(X, η) = (0, 0)` of the axis: there
`S_q = 3 - h - j ∂_η f / f` (`source_axis`) and `φ' (0) / φ (0) = ∂_η f / f`
(`phiAxis_logDeriv`).

Why it matters: the records of the profile keep a lower bound for the source `S_q`, so this
identity turns it into a lower bound for `κ`, without the normalization of the angular factor.
Proof idea: substitute the two displayed formulas in `κ = 4 - j φ' (0) / φ (0)`. -/
theorem exponent_eq_source :
    exponent H v = 1 + F.data.h +
      NaturalEntrance.Sq F.data.h W.axis.natural.profile.family.f
        W.axis.natural.profile.family.U W.axis.natural.profile.family.Ubar (0, 0) := by
  have hW0 : NaturalAxisData.W F.data.h W.axis.j 0 = -3 := by
    unfold NaturalAxisData.W NaturalAxisData.d
    ring
  have hH0 : NaturalAxisData.H F.data.h W.axis.j 0 = W.axis.j := by
    simp [NaturalAxisData.H, NaturalAxisData.d, NaturalAxisData.U]
  unfold exponent
  rw [phiAxis_logDeriv H v, source_axis W (eta := 0) ⟨by norm_num, by norm_num⟩, hW0, hH0]
  ring

/-- **A lower bound for the number `κ`.**
`κ > 7/2 + h + (19/20) Λ j² / (j² + σ²)`, with `h` the exponent of the profile, `Λ = W.axis.scale`,
`j = W.axis.j` and `σ = W.axis.preparation.sigma`. This is the bound (B.17) of the angular
source at the point `(X, η) = (0, 0)` (`source_axis_gt`), where `L = 1` and
`χ = j² / (j² + σ²)`, together with `exponent_eq_source`. With the normalization
`Φ (0, η) = 1` of Proposition B.2 the value is `κ = 4 + Λ j² / (j² + σ²)`; it is not proved
here. The statement is for every nominal profile, cone certificate `H` and modulation `v`.

Why it matters: `κ` is minus `(1 - t)` times the ratio of the vertical curl of the advection
term to the vertical curl of the velocity of the base flow at the origin. The bound gives
`κ > 0`, which the statements on multiples `c(t) u` of the constructed flow need
(`NavierStokesR3.breakdown_scalar_curl`).
Proof idea: `κ = 1 + h + S_q (0, 0)` (`exponent_eq_source`) and the lower bound
`S_q (0, 0) > 5/2 + (19/20) Λ j² / (j² + σ²)` (`source_axis_gt` at `η = 0`). -/
@[answers perturbation : family]
theorem exponent_gt :
    7 / 2 + F.data.h + 19 / 20 * W.axis.scale *
        (W.axis.j ^ 2 / (W.axis.j ^ 2 + W.axis.preparation.sigma ^ 2)) < exponent H v := by
  have hs := source_axis_gt W (eta := 0) ⟨by norm_num, by norm_num⟩
  have hL : NaturalAxisData.L F.data.h 0 = 1 := by simp [NaturalAxisData.L]
  have hH : NaturalAxisData.H F.data.h W.axis.j 0 = W.axis.j := by
    simp [NaturalAxisData.H, NaturalAxisData.d, NaturalAxisData.U]
  have hχ : NaturalAxisData.chi F.data.h W.axis.j W.axis.preparation.sigma 0 =
      W.axis.j ^ 2 / (W.axis.j ^ 2 + W.axis.preparation.sigma ^ 2) := by
    rw [NaturalAxisData.chi, hH]
  rw [hL, hχ] at hs
  rw [exponent_eq_source H v]
  linarith

/-- **The number `κ` exceeds `7/2`**, for every cone certificate `H` and modulation `v`: the
bound `exponent_gt` without its two positive terms. -/
theorem seven_halves_lt_exponent : 7 / 2 < exponent H v := by
  have h := exponent_gt H v
  have hχ : 0 ≤ W.axis.j ^ 2 / (W.axis.j ^ 2 + W.axis.preparation.sigma ^ 2) := by positivity
  have hprod : 0 ≤ 19 / 20 * W.axis.scale *
      (W.axis.j ^ 2 / (W.axis.j ^ 2 + W.axis.preparation.sigma ^ 2)) :=
    mul_nonneg (mul_nonneg (by norm_num) W.axis.scale_pos.le) hχ
  linarith [F.data.h_pos]

/-- **The number `κ` is at least `1 + h`.** For every cone certificate `H` and modulation `v`,
`1 + h ≤ exponent H v`, with `h` the exponent of the profile. This is a weaker form of
`exponent_gt`.

Why it matters: with `h > 0` it gives the positivity of `κ` (`exponent_pos`).
Proof idea: drop the positive terms of `exponent_gt`. -/
theorem one_add_le_exponent : 1 + F.data.h ≤ exponent H v := by
  have h := exponent_gt H v
  have hχ : 0 ≤ W.axis.j ^ 2 / (W.axis.j ^ 2 + W.axis.preparation.sigma ^ 2) := by positivity
  linarith [mul_nonneg W.axis.scale_pos.le hχ]

/-- **The number `κ` is positive.** For every cone certificate `H` and modulation `v`,
`0 < exponent H v`.

Why it matters: `κ > 0` is the hypothesis `kappa_pos` of `NavierStokesR3.AxisCurl.OriginCurl`,
so the base flow satisfies it and it is not an assumption of
`NavierStokesR3.breakdown_scalar_curl`.
Proof idea: `one_add_le_exponent` and `h > 0`. -/
theorem exponent_pos : 0 < exponent H v :=
  lt_of_lt_of_le (by linarith [F.data.h_pos]) (one_add_le_exponent H v)

end Base

end NavierStokes.AxisSwirl
