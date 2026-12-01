/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
import NavierStokes.Robustness.AxisCurl
import NavierStokes.Robustness.AxisSwirl
import NavierStokes.Robustness.OriginStrain
import Questions.NavierStokes

/-!
# A multiple of the constructed flow of Theorem 1.1: the curl of its force at the origin

## Motivation

Questions `perturbation` (Hou's first question; thought experiment `perturb`) and `force` (Hou's
second question): can the flow that the Lean proof of Theorem 1.1 constructs be multiplied by a
function of time, `c(t) u`, and keep its force, or keep a force that is smooth at the singular
point? `NavierStokesR3.AxisCurl` answers this for every flow whose vertical curl at the origin
is `2 α (1 - t)^(-(1 + h))` and whose advection term `(u · ∇) u` has the vertical curl
`-2 α κ (1 - t)^(-(2 + h))` there, with `0 < h < 1`, `α ≠ 0` and `κ > 0` (`AxisCurl.OriginCurl`).
This module shows that the constructed flow has these two curls, at every viscosity `ν > 0`,
and states the two conclusions for it: with the same force the factor is `1` near the singular
time, and with a force that is smooth at the singular point `c - 1` is flat at `t = 1`. The
first is for a factor with a nonzero limit at `t = 1`, the second for a factor that is smooth
at `1` with `c(1) ≠ 0`.

## The idea

For `t` close to `1` the constructed flow equals, near the points `(t, 0)`, the base flow of
Section 5 of the paper, rescaled to the viscosity. The two curls at the origin depend on the
field near the origin only, and the rescaling (10.22) to the viscosity `ν` does not change
them. So it is enough to compute them for the base velocity `u_B`. (In Lean:
`NavierStokesR3.CoreIsBase`, `AxisCurl.curlZ_scaledVelocity` and
`AxisCurl.curlZ_advection_scaledVelocity`.) For every `t < 1`:

* `curl_z u_B (t, 0) = 2 Ω (t, 0)`, where `Ω (t, z)` is the angular velocity of the base flow on
  the axis (`AxisSwirl.angularVelocity`), and `Ω (t, 0) = C⁻¹ φ₀ (1 - t)^(-(1 + h))`, with `C` the
  normalization of the profile and `φ₀ > 0` the swirl coefficient of the base flow at the origin
  (`AxisSwirl.phiAxis` at `0`);
* `curl_z ((u_B · ∇) u_B) (t, 0) = -2 κ Ω (t, 0) / (1 - t)`, with `κ = AxisSwirl.exponent`. The
  derivative of `u_B` in space at the origin is the rotation by `Ω (t, 0)`, the dilation of the
  horizontal plane by `-2 / (1 - t)` and the dilation of the axis by `4 / (1 - t)`
  (`OriginStrain.spatialDerivative_origin`, `AxisSwirl.spatialDerivative_axis`); the velocity at
  the origin is `j (1 - t)^(-(1/2 + h)) e_z`; and the angular velocity has a derivative along the
  axis (`AxisCurl.curlZ_advection_axis`, `AxisSwirl.advection_identity`).

So a flow with `CoreIsBase ν` has `OriginCurl` with the number `h` of the selected profile,
`α = selectedRotation` and `κ = selectedExponent`.

The number `κ` is positive: `AxisSwirl.exponent_gt` gives
`κ > 7/2 + h + (19/20) Λ j² / (j² + σ²)`, from the lower bound (B.17) of the angular source of the
profile at the axis. With the normalization `Φ (0, η) = 1` of Proposition B.2 the value is
`κ = 4 + Λ j² / (j² + σ²)`; that value is not proved (see `NavierStokes.AxisSwirl`).

The two conclusions of `NavierStokesR3.AxisCurl` hold under its hypotheses: `u`, `p` and the
pressure `π` of the multiple are smooth on a cylinder `(T, 1) × B(0, ρ)` with `ρ > 0`, and the
residual of `(u, p)` equals there a field that is smooth on all of space-time. For a flow with
the properties of Theorem 1.1 the smoothness of the fields, the smoothness of the force and the
equations are part of these properties. The pressure of the multiple is any pressure that is
smooth on the cylinder, that is near the origin before the singular time.

## Main results

* **definition** `NavierStokesR3.selectedExponent`: the number `κ = AxisSwirl.exponent` of the
  profile of the selected construction of Theorem 1.1.
* **definition** `NavierStokesR3.selectedRotation`: the number `α = C⁻¹ φ₀` of that profile.

The base flow, for every cone certificate `H`, modulation `v`, `upper`, `B` and every `t < 1`:

* **family** `NavierStokes.CoreCurl.curlZ_velocity`, `NavierStokes.CoreCurl.curlZ_advection`: the
  two displayed curls of the base velocity at the origin.
* **family** `NavierStokes.CoreCurl.originCurl`: the base velocity has `OriginCurl` with the
  number `h` of the profile, `α = C⁻¹ φ₀`, `κ = AxisSwirl.exponent H v`, from time `0` on.

The flow that the proof of Theorem 1.1 constructs:

* **construction** `NavierStokesR3.selectedExponent_gt`, `NavierStokesR3.selectedExponent_pos`:
  `κ > 7/2`, `κ > 0` for the profile of the selected construction.
* **family** `NavierStokesR3.CoreIsBase.originCurl`: a field with `CoreIsBase ν`, `ν > 0`, has
  `OriginCurl` with `h` the number of the selected profile, `α = selectedRotation` and
  `κ = selectedExponent`, from some time `T < 1` on.
* **family** `NavierStokesR3.ProblemStatement.CandidateProperties.eq_one_of_same_force`,
  `NavierStokesR3.ProblemStatement.CandidateProperties.sub_one_flat_of_smooth_force`: the two
  conclusions of `NavierStokesR3.AxisCurl` for fields with the properties of Theorem 1.1 and
  `OriginCurl`; the smoothness of the fields, the smoothness of the force and the equations come
  from `CandidateProperties`.
* **family** `NavierStokesR3.CoreIsBase.eq_one_of_same_force`,
  `NavierStokesR3.CoreIsBase.sub_one_flat_of_smooth_force`: the same for every field with the
  properties of Theorem 1.1 at viscosity `ν > 0` and `CoreIsBase ν`.
* **construction** `NavierStokesR3.breakdown_scalar_curl`: for every viscosity `ν > 0` there
  are a velocity `u`, a pressure, a force `f` and a compact set with the properties of
  Theorem 1.1, no global smooth solution of bounded energy for this force and zero datum,
  `RefinedProperties` and `CoreIsBase ν`, such that for every `ρ > 0`, `T' < 1` and every pressure
  `π` that is smooth on `(T', 1) × B(0, ρ)`: if `c` is differentiable on `(T', 1)` with a nonzero
  limit at `1` and the residual of `(c u, π)` is `f` on that set, then `c = 1` for `t` close to
  `1`; and if `c` is smooth at `1` with `c 1 ≠ 0` and the residual of `(c u, π)` agrees on that
  set with a field that is smooth at `(1, 0)`, then every derivative of `c - 1` vanishes at `1`.
  The witness is the flow of the construction; this is not a statement about every flow with
  the properties of Theorem 1.1.

## Relations

* The chain of corollaries: `NavierStokesR3.AxisCurl.eq_one_of_same_force` and
  `NavierStokesR3.AxisCurl.sub_one_flat_of_smooth_force` give the two statements for
  `CandidateProperties` with `OriginCurl`; with `NavierStokesR3.CoreIsBase.originCurl` these give
  the two statements for `CoreIsBase`; and `NavierStokesR3.breakdown_scalar_curl` applies them
  to the flow of `NavierStokesR3.breakdown_coreIsBase`, which has `CoreIsBase ν`.
* `NavierStokesR3.CoreIsBase.originCurl` follows from `NavierStokes.CoreCurl.originCurl` for the
  base velocity of the selected construction, `AxisCurl.curlZ_congr`,
  `AxisCurl.curlZ_advection_congr`, `AxisCurl.curlZ_scaledVelocity` and
  `AxisCurl.curlZ_advection_scaledVelocity`.
* `NavierStokes.CoreCurl.originCurl` follows from `curlZ_velocity`, `curlZ_advection`,
  `NavierStokes.AxisSwirl.angularVelocity_zero` and `NavierStokes.AxisSwirl.exponent_pos`. The
  two curls use `NavierStokes.AxisSwirl.vorticity_axis`,
  `NavierStokes.OriginStrain.spatialDerivative_origin`,
  `NavierStokes.AxisSwirl.spatialDerivative_axis`, `AxisCurl.curlZ_advection_axis` and
  `NavierStokes.AxisSwirl.advection_identity`.
* `NavierStokesR3.breakdown_scalar_rigid` has the conclusion "`c - 1` is flat at `t = 1`"
  under a hypothesis on the velocity difference `(c - 1) u`; here the hypothesis is on the
  force of the multiple.
* Used later: `NavierStokes.SelfSimilar.gradient_of_coreIsBase` uses `selectedRotation` for the
  rotation rate of the gradient of a flow with `CoreIsBase` at the origin.

## What stays open

* The headline is an existence statement: for each viscosity one flow, the one that the Lean
  proof of Theorem 1.1 selects, rescaled by (10.22). The two curls are proved for fields with
  `CoreIsBase ν`. Nothing is proved about other flows with the properties of Theorem 1.1.
* Only multiples `c(t) u` of the velocity by a function of time are covered. Nothing is claimed
  about any other perturbation of the flow, about a factor that depends on space, or about
  perturbations of the initial datum.
* Only the vertical component of the curl of the force at the one point `x = 0` is used. The
  equation for `c` that it gives is a necessary condition. Its solutions with `c → 0` are not
  excluded: the limit of `c` at `1` is assumed to exist and to be different from zero. No
  solution of the equation for `c` other than `c = 1` is shown to give a flow with the force `f`.
* The second statement gives that `c - 1` is flat at `t = 1`. It does not give `c = 1`, and it
  is not decided here whether a multiple with `c 1 ≠ 0`, `c ≠ 1` and a force that is smooth at
  the singular point exists (a factor with `c - 1` flat and not zero before the singular time,
  such as `c(t) = 1 + exp (-1 / (1 - t))` for `t < 1` and `c(t) = 1` for `t ≥ 1`, is not excluded).
* The flow is at rest until `1 - 2^(-5 × 10⁶⁹)` (`RefinedProperties`), so the two curls hold only
  later than that, from a time that is not computed.
* No bound: nothing estimates `c - 1` by the difference of two forces. These are not stability
  statements.
* The second pressure is smooth in `(t, x)` on `(T', 1) × B(0, ρ)`, that is before the singular
  time; it may be singular at the singular point. A pressure that is not smooth near the origin
  before the singular time is not covered. The equations of the multiple are used on that set
  only.
* For a multiple that solves the equations on all of space from rest with bounded energy,
  `c u = u` before the singular time follows from the uniqueness of smooth solutions (Lemma 10.5
  of the paper). The first statement is local and uses no initial condition; it concludes
  `c = 1` for `t` close to `1`, on an interval that is not computed.
* The value `κ = 4 + Λ j² / (j² + σ²)`; only the lower bound of `AxisSwirl.exponent_gt` is
  proved. The numbers `h`, `α`, `κ` and the time from which the two curls hold belong to a
  profile that exists by choice; they are not numerals.

## Implementation notes

No private declaration is used. The derivative of the base velocity at the origin is
`OriginStrain.spatialDerivative_origin` together with `AxisSwirl.spatialDerivative_axis`.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Equations (4.3) to (4.5): the leading field near the axis; (4.9): the angular source;
  (B.1) and (B.3): the axis data `U∗ = 4 η + j` and `φ∗`; Proposition B.3 with (B.17): the lower
  bound of the angular source; Lemma 5.1: the corrections of positive order vanish on the axis;
  Section 10.3: the uniqueness Lemma 10.5; Section 10.4: the rescaling (10.22); Theorem 1.1.
-/

noncomputable section

open Set Filter
open scoped Topology ContDiff

/-! ## The base flow at the origin -/

namespace NavierStokes.CoreCurl

open ProblemStatement
open NavierStokesR3.AxisCurl (curlZ curlZ_eq curlZ_advection_axis OriginCurl)

section Base

variable {F : OutgoingProfile.Profile} {W : NominalProfile.Witness F}
  (H : NominalConeAssembly.Certificate W) {ld : ModulatedProfileAssembly.LoopData W}
  (v : ModulatedProfileAssembly.Witness ld)

/-- **The vertical curl of the base velocity at the origin.** For `t < 1` it is twice the angular
velocity of the base flow at the origin.

Why it matters: with `AxisSwirl.angularVelocity_zero` this is the first formula of `OriginCurl`
for the base flow.
Proof idea: `AxisSwirl.vorticity_axis` at the origin, in the notation `curlZ`. -/
theorem curlZ_velocity (upper : ℝ) (B : ℕ) {t : ℝ} (ht : t < 1) :
    curlZ (AnnularSlowBase.velocity H v upper B) t 0 =
      2 * AxisSwirl.angularVelocity H v upper B t 0 := by
  have h := AxisSwirl.vorticity_axis H v upper B ht (x := (0 : ℝ^3)) (by simp) (by simp)
  simp only [PiLp.zero_apply] at h
  rw [curlZ_eq]
  exact h

/-- **The vertical curl of the advection term of the base flow at the origin.** For `t < 1` it
is `-2 κ Ω / (1 - t)`, with `Ω` the angular velocity of the base flow at the origin and
`κ = AxisSwirl.exponent H v`.

Why it matters: this is the second formula of `OriginCurl` for the base flow. It has the sign
opposite to the curl of the velocity, because `κ > 0`.
Proof idea: `AxisCurl.curlZ_advection_axis` at the origin gives
`2 (a₀ + a₁) Ω + 2 u_z ∂_z Ω` with the horizontal dilations `a₀ = a₁ = -2 / (1 - t)`
(`OriginStrain.spatialDerivative_origin`), the rotation `Ω` along the axis
(`AxisSwirl.spatialDerivative_axis`) and the axial velocity `u_z` at the origin. This is twice
the left side of `AxisSwirl.advection_identity`. -/
theorem curlZ_advection (upper : ℝ) (B : ℕ) {t : ℝ} (ht : t < 1) :
    curlZ (fun z ↦ advection (AnnularSlowBase.velocity H v upper B) z.1 z.2) t 0 =
      -(2 * AxisSwirl.exponent H v) * AxisSwirl.angularVelocity H v upper B t 0 / (1 - t) := by
  obtain ⟨h00, h11, h02, h12⟩ := OriginStrain.spatialDerivative_origin H v upper B ht
  -- the rotation along the axis
  have hx2 (s : ℝ) : ((0 : ℝ^3) + s • (coordinateVector 2 : ℝ^3)) 2 = s := by
    simp [coordinateVector]
  have hax (s : ℝ) := AxisSwirl.spatialDerivative_axis H v upper B ht
    (x := (0 : ℝ^3) + s • (coordinateVector 2 : ℝ^3)) (by simp [coordinateVector])
    (by simp [coordinateVector])
  have hΩ0 : ∀ᶠ s in 𝓝 (0 : ℝ), spatialDerivative (AnnularSlowBase.velocity H v upper B) t
      ((0 : ℝ^3) + s • coordinateVector 2) (coordinateVector 0) 1 =
        AxisSwirl.angularVelocity H v upper B t s :=
    Eventually.of_forall fun s ↦ by
      have h := (hax s).1
      rwa [hx2 s] at h
  have hΩ1 : ∀ᶠ s in 𝓝 (0 : ℝ), spatialDerivative (AnnularSlowBase.velocity H v upper B) t
      ((0 : ℝ^3) + s • coordinateVector 2) (coordinateVector 1) 0 =
        -AxisSwirl.angularVelocity H v upper B t s :=
    Eventually.of_forall fun s ↦ by
      have h := (hax s).2
      rwa [hx2 s] at h
  have hΩ := AxisSwirl.angularVelocity_hasDerivAt H v upper B ht
  have hval := AnnularSlowBase.origin H v upper B ht
  have key := curlZ_advection_axis (Ω := AxisSwirl.angularVelocity H v upper B t)
    ((AxisSwirl.base_contDiffAt H v upper B ht 0).of_le (by simp)) hval h00 h11 h02 h12 hΩ0 hΩ1 hΩ
  have hid := AxisSwirl.advection_identity H v upper B ht
  have hu2 : AnnularSlowBase.velocity H v upper B (t, 0) 2 =
      (1 - t) ^ (-CoordinateAlgebra.A F.data.h) * W.axis.j := by
    rw [hval]
    simp [coordinateVector]
  rw [hΩ.deriv, hu2] at hid
  rw [key]
  linear_combination 2 * hid

/-- **The two curls of the base flow at the origin.** For every `upper` and `B` the base velocity
has `OriginCurl` from time `0` on: for `0 < t < 1` its vertical curl at the origin is
`2 α (1 - t)^(-(1 + h))` and the vertical curl of its advection term there is
`-2 α κ (1 - t)^(-(2 + h))`, with `h` the number of the profile, `α = C⁻¹ φ₀ > 0`, `C` the
normalization of the profile and `φ₀ = AxisSwirl.phiAxis H v 0` the swirl coefficient at the
origin, and `κ = AxisSwirl.exponent H v > 0`.

Why it matters: the hypothesis `OriginCurl` of the two statements of `NavierStokesR3.AxisCurl`
has an instance: the base flow of every certificate and modulation.
Proof idea: `curlZ_velocity` and `curlZ_advection` with the formula
`Ω (t, 0) = C⁻¹ φ₀ (1 - t)^(-(1 + h))` of `AxisSwirl.angularVelocity_zero`; `φ₀ > 0` is
`AxisSwirl.phiAxis_pos` and `κ > 0` is `AxisSwirl.exponent_pos`. -/
theorem originCurl (upper : ℝ) (B : ℕ) :
    OriginCurl (AnnularSlowBase.velocity H v upper B) F.data.h
      (W.axis.normalization⁻¹ * AxisSwirl.phiAxis H v 0) (AxisSwirl.exponent H v) 0 := by
  have hφ : 0 < AxisSwirl.phiAxis H v 0 := AxisSwirl.phiAxis_pos H v ⟨by norm_num, by norm_num⟩
  have hC : 0 < W.axis.normalization⁻¹ := inv_pos.2 W.axis.normalization_pos
  have he : -CoordinateAlgebra.A F.data.h - 1 / 2 = -(1 + F.data.h) := by
    unfold CoordinateAlgebra.A
    ring
  refine
    { h_pos := F.data.h_pos
      h_lt := by linarith [F.data.h_lt_half]
      alpha_ne := (mul_pos hC hφ).ne'
      kappa_pos := AxisSwirl.exponent_pos H v
      lt_one := zero_lt_one
      curl := fun t _ ht ↦ ?_
      curl_advection := fun t _ ht ↦ ?_ }
  · rw [curlZ_velocity H v upper B ht, AxisSwirl.angularVelocity_zero H v upper B ht, he]
    ring
  · have hτ : 0 < 1 - t := sub_pos.2 ht
    have hp : (1 - t) ^ (-(2 + F.data.h)) = (1 - t) ^ (-(1 + F.data.h)) / (1 - t) := by
      rw [← Real.rpow_sub_one hτ.ne']
      congr 1
      ring
    rw [curlZ_advection H v upper B ht, AxisSwirl.angularVelocity_zero H v upper B ht, he, hp]
    ring

end Base

end NavierStokes.CoreCurl

/-! ## The constructed flow -/

namespace NavierStokesR3

open ProblemStatement ViscosityScaling
open NavierStokes
open NavierStokes.ProblemStatement (advection)
open AxisCurl

/-- The number `κ` of the profile of the selected construction of Theorem 1.1:
`AxisSwirl.exponent` for its cone certificate and its modulation, that is
`4 - j φ' (0) / φ (0)` with `j` the axis amplitude and `φ` the swirl coefficient of the base flow
on the axis. -/
def selectedExponent : ℝ :=
  AxisSwirl.exponent CorrectionInitialization.SelectedPrimary.certificate
    CorrectionInitialization.SelectedPrimary.modulation

/-- The number `α = C⁻¹ φ₀` of the profile of the selected construction of Theorem 1.1: the
angular velocity of the base flow at the origin is `α (1 - t)^(-(1 + h))`. -/
def selectedRotation : ℝ :=
  CorrectionInitialization.SelectedPrimary.nominal.axis.normalization⁻¹ *
    AxisSwirl.phiAxis CorrectionInitialization.SelectedPrimary.certificate
      CorrectionInitialization.SelectedPrimary.modulation 0

/-- The number `α` of the selected construction is positive. -/
theorem selectedRotation_pos : 0 < selectedRotation :=
  mul_pos (inv_pos.2 CorrectionInitialization.SelectedPrimary.nominal.axis.normalization_pos)
    (AxisSwirl.phiAxis_pos CorrectionInitialization.SelectedPrimary.certificate
      CorrectionInitialization.SelectedPrimary.modulation ⟨by norm_num, by norm_num⟩)

/-- **The number `κ` of the selected construction exceeds `7/2`**
(`AxisSwirl.seven_halves_lt_exponent`; `AxisSwirl.exponent_gt` is the full bound).

Why it matters: it is a number for the `κ` of the constructed flow, the exponent in the
amplitude equation `(1 - t) c' = κ (c² - c)` of its multiples.
Proof idea: the case of `AxisSwirl.seven_halves_lt_exponent` for the certificate and the
modulation of the selected construction. -/
theorem selectedExponent_gt : 7 / 2 < selectedExponent :=
  AxisSwirl.seven_halves_lt_exponent _ _

/-- The number `κ` of the selected construction is positive.

Why it matters: `κ > 0` is the clause `kappa_pos` of `OriginCurl`, so it is a theorem for the
constructed flow and not a hypothesis of `breakdown_scalar_curl`.
Proof idea: the case of `AxisSwirl.exponent_pos` for the selected construction. -/
theorem selectedExponent_pos : 0 < selectedExponent := AxisSwirl.exponent_pos _ _

/-- **The two curls at the origin of a field with `CoreIsBase`.** Let `u` have `CoreIsBase ν` with
`ν > 0`. Then there is `T < 1` such that `u` has `OriginCurl` from `T` on, with `h` the number of
the selected profile, `α = selectedRotation` and `κ = selectedExponent`: for `T < t < 1` the
vertical curl of `u` at the origin is `2 α (1 - t)^(-(1 + h))` and the vertical curl of
`(u · ∇) u` there is `-2 α κ (1 - t)^(-(2 + h))`.

Why it matters: every flow that is the rescaled base flow near the origin has the two curls
that `NavierStokesR3.AxisCurl` assumes. The constructed flow of Theorem 1.1 is one
(`NavierStokesR3.breakdown_coreIsBase`).
Proof idea: for `t` close to `1` the spatial slice of `u` agrees near the origin with that of
the rescaled base velocity, so the two curls agree (`AxisCurl.curlZ_congr`,
`AxisCurl.curlZ_advection_congr`). The rescaling does not change them at the origin, and
`CoreCurl.originCurl` gives them for the base velocity. -/
theorem CoreIsBase.originCurl {ν : ℝ} {u : VelocityField} (hc : CoreIsBase ν u) (hν : 0 < ν) :
    ∃ T : ℝ, OriginCurl u CorrectionInitialization.SelectedPrimary.h selectedRotation
      selectedExponent T := by
  obtain ⟨T, hT, heq⟩ := hc.eventuallyEq
  have hb := CoreCurl.originCurl CorrectionInitialization.SelectedPrimary.certificate
    CorrectionInitialization.SelectedPrimary.modulation
    CorrectionInitialization.SelectedPrimary.upper SelectedCandidateConstruction.selectedBudget
  have hslice (t : ℝ) (hTt : T < t) (ht : t < 1) :
      (fun y : Space ↦ u (t, y)) =ᶠ[𝓝 0] fun y ↦ scaledVelocity ν selectedBase (t, y) :=
    (heq t hTt ht).comp_tendsto ((continuous_const.prodMk continuous_id).tendsto (0 : Space))
  refine ⟨max T 0,
    { h_pos := hb.h_pos
      h_lt := hb.h_lt
      alpha_ne := hb.alpha_ne
      kappa_pos := selectedExponent_pos
      lt_one := max_lt hT zero_lt_one
      curl := fun t ht ht1 ↦ ?_
      curl_advection := fun t ht ht1 ↦ ?_ }⟩
  · rw [curlZ_congr (hslice t ((le_max_left T 0).trans_lt ht) ht1), curlZ_scaledVelocity hν]
    exact hb.curl t ((le_max_right T 0).trans_lt ht) ht1
  · rw [curlZ_advection_congr (hslice t ((le_max_left T 0).trans_lt ht) ht1),
      curlZ_advection_scaledVelocity hν]
    exact hb.curl_advection t ((le_max_right T 0).trans_lt ht) ht1

section Rigidity

variable {ν : ℝ} {u f : VelocityField} {p π : PressureField} {K : Set ℝ^3} {c : ℝ → ℝ}
  {h α κ T T' ρ : ℝ}

/-- Fields with the properties of Theorem 1.1 are smooth on `(T₁, 1) × B(0, ρ)` for `T₁ ≥ 0`, and
solve the equations with the force `f` there. -/
private theorem candidate_restrict (hcand : CandidateProperties ν u p f K) {T₁ : ℝ}
    (hT₁ : 0 ≤ T₁) (ρ : ℝ) :
    ContDiffOn ℝ ∞ u (Ioo T₁ 1 ×ˢ Metric.ball (0 : Space) ρ) ∧
      ContDiffOn ℝ ∞ p (Ioo T₁ 1 ×ˢ Metric.ball (0 : Space) ρ) ∧
      ∀ z ∈ Ioo T₁ 1 ×ˢ Metric.ball (0 : Space) ρ, navierStokesResidual ν u p z.1 z.2 = f z := by
  have hsub : Ioo T₁ 1 ×ˢ Metric.ball (0 : Space) ρ ⊆ Ico (0 : ℝ) 1 ×ˢ (univ : Set Space) :=
    Set.prod_mono (fun t ht ↦ ⟨hT₁.trans ht.1.le, ht.2⟩) (subset_univ _)
  exact ⟨hcand.velocity_smooth.mono hsub, hcand.pressure_smooth.mono hsub,
    fun z hz ↦ hcand.navier_stokes z.1 ⟨hT₁.trans_lt hz.1.1, hz.1.2⟩ z.2⟩

/-- The interval on which the two general theorems are applied: after `T`, after `T'` and after
time `0`. -/
private theorem restrict_interval (hT : T < 1) (hT' : T' < 1) :
    (0 : ℝ) ≤ max (max T T') 0 ∧ T ≤ max (max T T') 0 ∧ T' ≤ max (max T T') 0 ∧
      max (max T T') 0 < 1 :=
  ⟨le_max_right _ _, (le_max_left T T').trans (le_max_left _ _),
    (le_max_right T T').trans (le_max_left _ _), max_lt (max_lt hT hT') zero_lt_one⟩

/-- **With the same force, a multiple of a flow with the properties of Theorem 1.1 and
`OriginCurl`, whose factor has a nonzero limit at the singular time, equals the flow near that
time.** Let `(u, p, f)` have the properties of Theorem 1.1 at viscosity
`ν`, and let `u` have `OriginCurl u h α κ T`. Let `π` be a pressure that is smooth on
`(T', 1) × B(0, ρ)`, with `ρ > 0` and `T' < 1`, and let `c` be differentiable on `(T', 1)` with a
nonzero limit at `1`. If the residual of `(c u, π)` at viscosity `ν` equals `f` on
`(T', 1) × B(0, ρ)`, then `c = 1` on some interval `(T'', 1)`.

Why it matters: for a flow with the properties of Theorem 1.1 the hypotheses of
`AxisCurl.eq_one_of_same_force` on the flow itself are part of these properties; only
`OriginCurl` and the hypotheses on the multiple remain.
Proof idea: on `(max T T' 0, 1) × B(0, ρ)` the fields are smooth and solve the equations with
the smooth force `f` (`CandidateProperties`), `OriginCurl` holds from that time on
(`OriginCurl.mono`), and `AxisCurl.eq_one_of_same_force` applies. -/
theorem ProblemStatement.CandidateProperties.eq_one_of_same_force
    (hcand : CandidateProperties ν u p f K) (tr : OriginCurl u h α κ T) (hρ : 0 < ρ)
    (hT' : T' < 1) (hπ : ContDiffOn ℝ ∞ π (Ioo T' 1 ×ˢ Metric.ball (0 : Space) ρ))
    (hc : ∀ t ∈ Ioo T' 1, DifferentiableAt ℝ c t) {c₀ : ℝ} (hlim : Tendsto c (𝓝[<] 1) (𝓝 c₀))
    (hc₀ : c₀ ≠ 0)
    (hsame : ∀ z ∈ Ioo T' 1 ×ˢ Metric.ball (0 : Space) ρ,
      navierStokesResidual ν (TimeCut.cut c u) π z.1 z.2 = f z) :
    ∃ T'' : ℝ, T'' < 1 ∧ ∀ t : ℝ, T'' < t → t < 1 → c t = 1 := by
  obtain ⟨h0, hTT, hT'T, hlt⟩ := restrict_interval tr.lt_one hT'
  have hsub : Ioo (max (max T T') 0) 1 ×ˢ Metric.ball (0 : Space) ρ ⊆
      Ioo T' 1 ×ˢ Metric.ball (0 : Space) ρ :=
    Set.prod_mono (Ioo_subset_Ioo_left hT'T) Subset.rfl
  obtain ⟨hu, hp, hres⟩ := candidate_restrict hcand h0 ρ
  exact AxisCurl.eq_one_of_same_force hρ (tr.mono hTT hlt) hu hp (hπ.mono hsub)
    hcand.force_smooth hres (fun t ht ↦ hc t ⟨hT'T.trans_lt ht.1, ht.2⟩) hlim hc₀
    (fun z hz ↦ hsame z (hsub hz))

/-- **A force that is smooth at the singular point forces `c - 1` to be flat, for a flow with
the properties of Theorem 1.1 and `OriginCurl`.** Let `(u, p, f)` have the properties of
Theorem 1.1 at viscosity
`ν`, and let `u` have `OriginCurl u h α κ T`. Let `π` be a pressure that is smooth on
`(T', 1) × B(0, ρ)`, with `ρ > 0` and `T' < 1`, and let `c` be smooth at `1` with `c 1 ≠ 0`. If
the residual of `(c u, π)` at viscosity `ν` agrees on `(T', 1) × B(0, ρ)` with a field `g` that
is smooth at the singular point `(1, 0)`, then every derivative of `c - 1` vanishes at `1`.

Why it matters: the second conclusion of `NavierStokesR3.AxisCurl` for flows with the
properties of Theorem 1.1, with `OriginCurl` as the only extra hypothesis on the flow.
Proof idea: as for `CandidateProperties.eq_one_of_same_force`, with
`AxisCurl.sub_one_flat_of_smooth_force`. -/
theorem ProblemStatement.CandidateProperties.sub_one_flat_of_smooth_force
    (hcand : CandidateProperties ν u p f K) (tr : OriginCurl u h α κ T) (hρ : 0 < ρ)
    (hT' : T' < 1) (hπ : ContDiffOn ℝ ∞ π (Ioo T' 1 ×ˢ Metric.ball (0 : Space) ρ))
    (hc : ContDiffAt ℝ ∞ c 1) (hc1 : c 1 ≠ 0) {g : VelocityField}
    (hg : ContDiffAt ℝ ∞ g ((1 : ℝ), (0 : Space)))
    (hforce : ∀ z ∈ Ioo T' 1 ×ˢ Metric.ball (0 : Space) ρ,
      navierStokesResidual ν (TimeCut.cut c u) π z.1 z.2 = g z) (m : ℕ) :
    iteratedDeriv m (fun t ↦ c t - 1) 1 = 0 := by
  obtain ⟨h0, hTT, hT'T, hlt⟩ := restrict_interval tr.lt_one hT'
  have hsub : Ioo (max (max T T') 0) 1 ×ˢ Metric.ball (0 : Space) ρ ⊆
      Ioo T' 1 ×ˢ Metric.ball (0 : Space) ρ :=
    Set.prod_mono (Ioo_subset_Ioo_left hT'T) Subset.rfl
  obtain ⟨hu, hp, hres⟩ := candidate_restrict hcand h0 ρ
  exact AxisCurl.sub_one_flat_of_smooth_force hρ (tr.mono hTT hlt) hu hp (hπ.mono hsub)
    hcand.force_smooth hres hc hc1 hg (fun z hz ↦ hforce z (hsub hz)) m

/-- **The same force, for every field that is the rescaled base flow near the origin.** Let
`(u, p, f)` have the properties of Theorem 1.1 at a viscosity `ν > 0` and `CoreIsBase ν`. Let
`π` be smooth on `(T', 1) × B(0, ρ)`, `ρ > 0`, `T' < 1`, and let `c` be differentiable on
`(T', 1)` with a nonzero limit at `1`. If the residual of `(c u, π)` equals `f` on
`(T', 1) × B(0, ρ)`, then `c = 1` on some interval `(T'', 1)`.

Why it matters: the statement has no hypothesis on the curls: for a flow with `CoreIsBase ν`
they are theorems. It holds for every such flow, not only for the constructed one.
Proof idea: `CoreIsBase.originCurl` gives `OriginCurl`; then
`CandidateProperties.eq_one_of_same_force`. -/
theorem CoreIsBase.eq_one_of_same_force (hb : CoreIsBase ν u) (hν : 0 < ν)
    (hcand : CandidateProperties ν u p f K) (hρ : 0 < ρ) (hT' : T' < 1)
    (hπ : ContDiffOn ℝ ∞ π (Ioo T' 1 ×ˢ Metric.ball (0 : Space) ρ))
    (hc : ∀ t ∈ Ioo T' 1, DifferentiableAt ℝ c t) {c₀ : ℝ} (hlim : Tendsto c (𝓝[<] 1) (𝓝 c₀))
    (hc₀ : c₀ ≠ 0)
    (hsame : ∀ z ∈ Ioo T' 1 ×ˢ Metric.ball (0 : Space) ρ,
      navierStokesResidual ν (TimeCut.cut c u) π z.1 z.2 = f z) :
    ∃ T'' : ℝ, T'' < 1 ∧ ∀ t : ℝ, T'' < t → t < 1 → c t = 1 := by
  obtain ⟨T₀, tr⟩ := hb.originCurl hν
  exact hcand.eq_one_of_same_force tr hρ hT' hπ hc hlim hc₀ hsame

/-- **A smooth force, for every field that is the rescaled base flow near the origin.** Let
`(u, p, f)` have the properties of Theorem 1.1 at a viscosity `ν > 0` and `CoreIsBase ν`. Let
`π` be smooth on `(T', 1) × B(0, ρ)`, `ρ > 0`, `T' < 1`, and let `c` be smooth at `1` with
`c 1 ≠ 0`. If the residual of `(c u, π)` agrees on `(T', 1) × B(0, ρ)` with a field `g` that is
smooth at the singular point `(1, 0)`, then every derivative of `c - 1` vanishes at `1`.

Why it matters: the second conclusion for every flow with the properties of Theorem 1.1 and
`CoreIsBase ν`, with no hypothesis on the curls.
Proof idea: `CoreIsBase.originCurl` gives `OriginCurl`; then
`CandidateProperties.sub_one_flat_of_smooth_force`. -/
theorem CoreIsBase.sub_one_flat_of_smooth_force (hb : CoreIsBase ν u) (hν : 0 < ν)
    (hcand : CandidateProperties ν u p f K) (hρ : 0 < ρ) (hT' : T' < 1)
    (hπ : ContDiffOn ℝ ∞ π (Ioo T' 1 ×ˢ Metric.ball (0 : Space) ρ))
    (hc : ContDiffAt ℝ ∞ c 1) (hc1 : c 1 ≠ 0) {g : VelocityField}
    (hg : ContDiffAt ℝ ∞ g ((1 : ℝ), (0 : Space)))
    (hforce : ∀ z ∈ Ioo T' 1 ×ˢ Metric.ball (0 : Space) ρ,
      navierStokesResidual ν (TimeCut.cut c u) π z.1 z.2 = g z) (m : ℕ) :
    iteratedDeriv m (fun t ↦ c t - 1) 1 = 0 := by
  obtain ⟨T₀, tr⟩ := hb.originCurl hν
  exact hcand.sub_one_flat_of_smooth_force tr hρ hT' hπ hc hc1 hg hforce m

end Rigidity

/-- **Theorem 1.1 with the rigidity of multiples, for every pressure that is smooth near the
origin before the singular time.** For every viscosity
`ν > 0` there are a velocity `u`, a pressure, a force `f` and a compact set with the properties
of Theorem 1.1, no global smooth solution of bounded energy for this force and zero datum,
`RefinedProperties` and `CoreIsBase ν`, such that for every function `c` of time, every `ρ > 0`
and `T' < 1` and every pressure `π` that is smooth on `(T', 1) × B(0, ρ)`:

* if `c` is differentiable on `(T', 1)` with a nonzero limit at `1` and the residual of
  `(c u, π)` equals `f` on `(T', 1) × B(0, ρ)`, then `c = 1` on some interval `(T'', 1)`;
* if `c` is smooth at `1` with `c 1 ≠ 0` and the residual of `(c u, π)` agrees on
  `(T', 1) × B(0, ρ)` with a field that is smooth at the singular point `(1, 0)`, then every
  derivative of `c - 1` vanishes at `1`.

So a multiple `c(t) u` of this flow whose factor is differentiable on `(T', 1)` and has a
nonzero limit at `t = 1`, with any pressure that is smooth on `(T', 1) × B(0, ρ)`, has the force
`f` on that set only if `c = 1` for `t` close to `1`. If the factor is smooth at `1` with
`c 1 ≠ 0` and the force of the multiple extends smoothly to the singular point, then `c - 1` is
flat at `t = 1`. A factor that tends to zero or has no limit at `t = 1` is not covered. The
fields are those that the proof constructs; this is not a statement about every flow with the
properties of Theorem 1.1.

Why it matters: among the multiples `c(t) u` of the constructed flow whose factor has a nonzero
limit at `t = 1`, with any pressure that is smooth near the origin before the singular time, the
force fixes the factor near the singular time. The condition is on the force and no pressure has
to be known, because only the vertical curl of the force at the origin is used. This is not a
stability statement: it bounds nothing by the difference of two forces.
Proof idea: the flow of `breakdown_coreIsBase` has `CoreIsBase ν`, and
`CoreIsBase.eq_one_of_same_force` and `CoreIsBase.sub_one_flat_of_smooth_force` give the two
clauses. -/
@[answers perturbation force : construction]
theorem breakdown_scalar_curl (ν : ℝ) (hν : 0 < ν) :
    ∃ u : VelocityField, ∃ p : PressureField, ∃ f : VelocityField, ∃ K : Set ℝ^3,
      CandidateProperties ν u p f K ∧
      ¬ Nonempty (GlobalFiniteEnergySolution ν f) ∧
      RefinedProperties u p f ∧ CoreIsBase ν u ∧
      (∀ (c : ℝ → ℝ) (π : PressureField) (ρ T' c₀ : ℝ), 0 < ρ → T' < 1 →
        ContDiffOn ℝ ∞ π (Ioo T' 1 ×ˢ Metric.ball (0 : ℝ^3) ρ) →
        (∀ t ∈ Ioo T' 1, DifferentiableAt ℝ c t) → Tendsto c (𝓝[<] 1) (𝓝 c₀) → c₀ ≠ 0 →
        (∀ z ∈ Ioo T' 1 ×ˢ Metric.ball (0 : ℝ^3) ρ,
          navierStokesResidual ν (TimeCut.cut c u) π z.1 z.2 = f z) →
        ∃ T'' : ℝ, T'' < 1 ∧ ∀ t : ℝ, T'' < t → t < 1 → c t = 1) ∧
      ∀ (c : ℝ → ℝ) (π : PressureField) (g : VelocityField) (ρ T' : ℝ), 0 < ρ → T' < 1 →
        ContDiffOn ℝ ∞ π (Ioo T' 1 ×ˢ Metric.ball (0 : ℝ^3) ρ) →
        ContDiffAt ℝ ∞ c 1 → c 1 ≠ 0 → ContDiffAt ℝ ∞ g ((1 : ℝ), (0 : ℝ^3)) →
        (∀ z ∈ Ioo T' 1 ×ˢ Metric.ball (0 : ℝ^3) ρ,
          navierStokesResidual ν (TimeCut.cut c u) π z.1 z.2 = g z) →
        ∀ m : ℕ, iteratedDeriv m (fun t ↦ c t - 1) 1 = 0 := by
  obtain ⟨u, p, f, K, hc, hn, hr, hb⟩ := breakdown_coreIsBase ν hν
  exact ⟨u, p, f, K, hc, hn, hr, hb,
    fun c π ρ T' c₀ hρ hT' hπ hcd hlim hc₀ hsame ↦
      hb.eq_one_of_same_force hν hc hρ hT' hπ hcd hlim hc₀ hsame,
    fun c π g ρ T' hρ hT' hπ hcs hc1 hg hforce m ↦
      hb.sub_one_flat_of_smooth_force hν hc hρ hT' hπ hcs hc1 hg hforce m⟩

end NavierStokesR3
