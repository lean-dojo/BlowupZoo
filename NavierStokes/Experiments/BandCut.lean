/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
import NavierStokes.Experiments.BaseGerm
import NavierStokes.Experiments.Circulation
import NavierStokes.Periodic.Periodize.PDE
import NavierStokes.Robustness.ResidualLine
import NavierStokes.Robustness.Theorem
import Questions.NavierStokes

/-!
# Two cuts of a flow toward the base flow: the force, its moments and the speed at the origin

## Motivation

Question `truncation` (Hou's fourth question), thought experiment `truncate` (keep `N` pulse
bands): if the waves and the corrections of the flow of Theorem 1.1 are kept in the pulse bands
above a scale and removed below it, what force does the field that is left need, and does its
speed still blow up? At viscosity one and near the singular point `(1, 0)` the flow of
Theorem 1.1 is the base flow `(u_B, p_B)` of Proposition 5.5 of the paper plus the waves and
the corrections of Sections 7 to 9. The theorems of `NavierStokes.Experiments.BaseGerm` say
what force a field needs that agrees with the base velocity `u_B` near the singular point
before time one. This module proves the agreement for two cuts of the whole difference
`u - u_B` (`cutField` in time, `scaleCut` at a similarity scale), not for a truncation that
keeps finitely many pulse bands and rebuilds their corrections. It adds the moments of the
force of a field that agrees with `u_B`, and it says how the speed at the origin grows between
two times.

## The idea

`cutField c u w` is the field `w + c (t) (u - w)` for a function `c` of time, and
`scaleCut h c u w` is the field `w + c (q) (u - w)` for a function `c` of the similarity scale
`q`. With `w` the base flow, the cut field is the base flow where `c = 0` and the field `u`
where `c = 1`.

The two cuts agree with the base velocity near the points concerned (`cutField_eventuallyEq`:
if `c` vanishes from `T₂` on, `cutField c u w` agrees with `w` near every point with `t > T₂`;
`scaleCut_eventuallyEq`, `exists_nhds_scale_lt`: for `0 < h < 1/2`, if `c` vanishes for
`q ≤ Q₀` then `scaleCut h c u w` agrees with `w` near every point with `t < 1` and `q < Q₀`,
and for `Q₀ > 0` the points with `t < 1` of a neighbourhood of the singular point have
`q < Q₀`). Where a flow is kept, its force is kept (`cutField_eventuallyEq_flow`: if `c = 1`
until `T₁`, `cutField c u w` agrees with `u` near every point with `t < T₁`;
`residual_cutField_of_lt`: so the residual of `(cutField c u w, cutField c p π)` is that of
`(u, p)` before `T₁`, at every viscosity).

Since the cut velocities agree with the base velocity near these points, the theorems of
`NavierStokes.Experiments.BaseGerm` apply to them: with every pressure whose space slices are
differentiable, no function that is continuous at the singular point is the force of a cut
velocity. At viscosity one the means over the circles give more: the moments of the residual
above a threshold are infinite, for every field that agrees with the base velocity near the
singular point before time one and every pressure with `C¹` space slices
(`NavierStokes.Experiments.Circulation`). The speed of the base velocity at the origin tends
to infinity, and both cut fields are the base velocity at the origin for the times close to
one. So their speed at the origin tends to infinity too.

The statements on the speed between two times are about a velocity that is
`j (1 - t)^(-a) e_z` at the origin at the two times, with `j ≥ 0`: the ratio of its speeds
there is the ratio of the remaining times `1 - t` to the power `a`. Near the singular time the
velocity of a flow with `NavierStokesR3.RefinedProperties` has this form with `a = 1/2 + h`.

## Main results

The hypothesis of `NavierStokes.Experiments.BaseGerm`. A velocity field `u` agrees with the
base velocity near the points before the singular time in a neighbourhood of the singular
point: there is a neighbourhood `U` of `(1, 0)` in space-time such that `u = u_B` on a
neighbourhood of every point `z` of `U` with `t < 1` (in Lean:
`∀ z ∈ U, z.1 < 1 → u =ᶠ[𝓝 z] u_B`). The statements on the moments assume it. The cut fields
satisfy it for every velocity field `u`: `cutField c u u_B` if `c` vanishes from a time
`T₂ < 1` on, and `scaleCut h c u u_B` with `h = SelectedPrimary.h` if `c` vanishes for
`q ≤ Q₀`, `Q₀ > 0`. In the statements on the cuts `u` is an arbitrary velocity field. It need
not be smooth or divergence free. Only `selected_cutField_stop` asks that `(u, p)` is a flow
with the properties of Theorem 1.1.

The pressure. `selected_cutField_exists_residual_ge`, `selected_cutField_residual_unbounded`,
the statements named `…force_not_continuousAt…` and the statements on the moments are for an
arbitrary pressure `p` whose space slices `y ↦ p (t, y)` are differentiable at the points
concerned (`C¹` for the moments). Nothing is assumed about its dependence on time.
`selected_scaleCut_not_candidate` asks nothing of the pressure. `selected_cutField_residual_bounds`
and `selected_cutField_stop` are about the cut pressure `p_B + c (p - p_B)`.

Conventions. Unless a viscosity `ν` is named, the residual is
`NavierStokes.ProblemStatement.navierStokesResidual`, that is `∂ₜu + (u · ∇) u - Δu + ∇p`, at
viscosity one, the normalization of the base flow. The base flow is that of the profile
`SelectedPrimary` of the construction of Theorem 1.1, with `upper = SelectedPrimary.upper` and
every `B` (the construction uses `B = SelectedCandidateConstruction.selectedBudget`):
`u_B = selectedBaseVelocity B`, `p_B = selectedBasePressure B`, and `h = SelectedPrimary.h`,
`0 < h < 1/2`. In `selected_cutField_force_not_continuousAt_at_viscosity` the base velocity is
replaced by its rescaling `√ν u_B (t, x / √ν)` (`ViscosityScaling.scaledVelocity ν u_B`, the
rescaling (10.22) of the paper), and the residual is the one at viscosity `ν`
(`NavierStokesR3.ProblemStatement.navierStokesResidual ν`). The statements on the speed at the
origin between two times do not use the base flow.

* **definition** `NavierStokes.Experiments.BandCut.cutField`: `cutField c u w` is the field
  `w + c (u - w)` for a function `c` of time. It is `u` where `c = 1` and `w` where `c = 0`. It
  is used for velocities and for pressures.
* **definition** `NavierStokes.Experiments.BandCut.scaleCut`: `scaleCut h c u w` is the field
  `w + c (q) (u - w)` for a function `c` of the similarity scale
  `q = PhysicalWaveSum.physicalQ h`. The band `n` of the construction is the strip
  `Q_n / 2 < q < 2 Q_n`, `Q_n = 2⁻ⁿ`. With `w` the base flow and `c` equal to `0` for
  `q ≤ Q_N / 2` and to `1` for `q ≥ Q_N`, the whole correction `u - w` is removed where
  `q ≤ Q_N / 2` and kept where `q ≥ Q_N`; in between it is multiplied by `c`. The bands overlap,
  so this is not an exact truncation of the sum over the bands.

The corrections cut in time:

* **family** `NavierStokes.Experiments.BandCut.selected_cutField_force_not_continuousAt`: the
  absence of a force that is continuous at the singular point, for the velocity `u_B + c (u - u_B)`
  with every pressure with differentiable space slices, for every velocity field `u` (for example
  a flow of Theorem 1.1) and every function `c` of time that vanishes from some `T₂ < 1` on. This
  shows that the hypothesis can be met. For `c = 0` the field is `u_B` itself
  (`cutField_of_zero`) and the statements are those of `NavierStokes.BaseForce`.
  `selected_cutField_force_not_continuousAt_at_viscosity`: the same at every viscosity `ν > 0`,
  for the rescaled base velocity `w` and the field `w + c (u - w)`.
* **family** `NavierStokes.Experiments.BandCut.selected_cutField_residual_bounds`: the two-sided
  bound at every angle for the flow `(u_B + c (u - u_B), p_B + c (p - p_B))`, on the circles
  after `T₂`.
* **family** `NavierStokes.Experiments.BandCut.selected_cutField_axis_tendsto`: the speed of
  `u_B + c (u - u_B)` at the origin still tends to infinity as `t ↑ 1`.
* **family** `NavierStokes.Experiments.BandCut.selected_cutField_stop`: for every flow `(u, p)`
  with the properties of Theorem 1.1 at viscosity one, with force `f`, and all `T₁ < T₂ < 1`,
  the flow `(u_B + c (u - u_B), p_B + c (p - p_B))` with the cutoff `c = TimeCut.stop T₁ T₂` has
  the residual `f` at every point with `0 < t < T₁`, and no function that equals its residual at
  the points with `T₂ < t < 1` is continuous at the singular point.

The whole correction removed below a similarity scale:

* **family** `NavierStokes.Experiments.BandCut.selected_scaleCut_force_not_continuousAt`,
  `selected_scaleCut_not_candidate`,
  `NavierStokes.Experiments.BandCut.selected_scaleCut_axis_tendsto`: for every velocity field
  `u`, every `Q₀ > 0` and every function `c` that vanishes for `q ≤ Q₀`, the velocity
  `u_B + c (q) (u - u_B)` has, with every pressure whose space slices are differentiable before
  the singular time, no force that is continuous at the singular point; it is not the velocity
  of a flow with the properties of Theorem 1.1 at viscosity one; and its speed at the origin
  still tends to infinity as `t ↑ 1`.
* **general lemma** `NavierStokes.Experiments.BandCut.scaleCut_eventuallyEq_flow`: what the cut
  means above the scale. For `0 < h < 1/2`, if `c = 1` for `q ≥ Q₁`, `scaleCut h c u w` agrees with
  `u` near every point with `t < 1` and `q > Q₁`.

The moments of the force above a threshold, for every pressure:

* **family** `NavierStokes.Experiments.BandCut.selected_lintegral_residual_eq_top`: if `u`
  agrees with `u_B` near the points with `t < 1` of a neighbourhood `U` of the singular point
  and the space slices of the pressure `p` are `C¹` there, then for every
  `a ≥ (5/2 - h) / (3/2 + h)` the iterated lower integral of the `a`-th power of the residual
  of `(u, p)` over the points of `U` before the singular time is infinite
  (`NavierStokes.Experiments.Circulation`). The threshold is below `5/3`.
* **family** `NavierStokes.Experiments.BandCut.selected_scaleCut_lintegral_eq_top`,
  `selected_cutField_lintegral_eq_top`: the two cuts are instances.
* **family** `NavierStokes.Experiments.BandCut.selected_lintegral_rpow_residual_critical_eq_top`,
  `selected_lintegral_rpow_residual_eq_top`: the same for the norms `L^a` in time of `L^b` in space,
  `b ≥ 1`, on the critical line `2 / a + 3 / b = 3` and for `a ((3/2 + h) - (3/2 - h) / b) ≥ 1`.

The speed at the origin:

* **general lemma** `NavierStokes.Experiments.BandCut.speed_ratio`: if
  `u (t, 0) = j (1 - t)^(-a) e_z` at two times `t₁, t₂ < 1`, with `j ≥ 0`, then
  `‖u (t₂, 0)‖ = ((1 - t₁) / (1 - t₂))^a ‖u (t₁, 0)‖`.
* **general lemma** `NavierStokes.Experiments.BandCut.speed_halvings`: for `a = 1/2 + h`,
  `0 ≤ h ≤ 1/1000` and `1 - t₂ = (1 - t₁) / 2^N`, `N` a natural number, the factor is
  `2^(N (1/2 + h))`, which lies between `2^(N/2)` and `2^(501 N / 1000)` (real powers).
* **family** `NavierStokes.Experiments.BandCut.refined_speed`: for every velocity with
  `NavierStokesR3.RefinedProperties` there are `0 < h ≤ 1/1000`, `j > 0` and `T < 1`, those of
  the field `origin`, such that both statements hold for all times in `(T, 1)`.
* **construction** `NavierStokes.Experiments.BandCut.exists_flow_speed_halvings`: an instance.
  For every viscosity `ν > 0` there is a flow with the properties of Theorem 1.1 that has this
  growth of the speed at the origin.

## Relations

Earlier results used. `NavierStokes.Experiments.BaseGerm` has the theorems on every field that
agrees with the base velocity, and this module uses six of them: `selected_exists_residual_ge`
(in `selected_cutField_exists_residual_ge`), `selected_exists_residual_bounds` (in
`selected_cutField_residual_bounds`), `selected_residual_unbounded` (in
`selected_cutField_residual_unbounded`), `selected_force_not_continuousAt` (in
`selected_cutField_force_not_continuousAt` and `selected_scaleCut_force_not_continuousAt`),
`selected_force_not_continuousAt_at_viscosity` (in
`selected_cutField_force_not_continuousAt_at_viscosity`) and `selected_not_candidate` (in
`selected_scaleCut_not_candidate`). From other modules: `NavierStokes.AnnularSlowBase.axis_tendsto`
(the speed of the base velocity at the origin),
`NavierStokes.PeriodicLocalization.residual_viscosity_congr` (the residual at a point depends
only on the fields near the point), `NavierStokes.AnnularEndpoint.physicalQ_tendsto_zero` and
`NavierStokes.AxisPreservation.physicalQ_origin_tendsto` (the similarity scale tends to zero at
the singular point), the cutoff `NavierStokesR3.TimeCut.stop`, the moments
`lintegral_slice_residual_eq_top_of_eventuallyEq` and `lintegral_rpow_slice_residual_eq_top` of
`NavierStokes.Experiments.Circulation`, and `NavierStokesR3.breakdown_refined`.

Corollaries inside the module. `selected_cutField_stop` follows from `residual_cutField_of_lt`
and `selected_cutField_force_not_continuousAt`. `selected_scaleCut_lintegral_eq_top` and
`selected_cutField_lintegral_eq_top` are corollaries of `selected_lintegral_residual_eq_top`,
and `selected_lintegral_rpow_residual_critical_eq_top` of
`selected_lintegral_rpow_residual_eq_top`. `speed_halvings` is `speed_ratio` with the ratio
`2^N`, `refined_speed` follows from both, and `exists_flow_speed_halvings` is `refined_speed`
for the fields of `NavierStokesR3.breakdown_refined`. No module of the library imports this
one.

## What stays open

* The truncations that are constructed are `cutField`, which cuts the corrections `u - u_B` in
  time, and `scaleCut`, which cuts them below a similarity scale. Both cut
  the whole difference `u - u_B`, waves and corrections together, with a transition region in
  which the field is neither `u` nor `u_B`; a truncation that keeps the pulses of the first `N`
  bands and rebuilds their corrections is not constructed. That another way of keeping `N` bands
  gives a field that agrees with the base velocity near the points before the singular time
  close to the singular point is the hypothesis of the general statements of
  `NavierStokes.Experiments.BaseGerm`, not a result.
* For a general pressure the lower bound of `selected_cutField_exists_residual_ge` is at one
  point of each circle, and the point depends on the pressure. The two-sided bound of
  `selected_cutField_residual_bounds` is for the cut pressure `p_B + c (p - p_B)`, which is the
  base pressure after `T₂`. No bound on circles is stated for `scaleCut`.
* The base flow is at viscosity one, the normalization of `NavierStokes.BaseForce`. The
  moments, the bounds for `cutField` and all statements about `scaleCut` are at viscosity one
  only. For `cutField` the absence of a continuous force is also stated at every viscosity
  `ν > 0` (`selected_cutField_force_not_continuousAt_at_viscosity`).
* The space slices of the pressure must be differentiable at the points concerned. The proofs
  use the gradient of the pressure there; Lean's `fderiv` is defined without this hypothesis,
  but then it is zero and is not a gradient. The moments ask for `C¹` space slices.
* The radius `X` and the constants `c₀`, `C`, `q₀` of the bounds for `cutField` are not
  computed. They come from the existence statements of `NavierStokes.BaseForce`.
* The speed statements are at the one point `x = 0`. Nothing is said about the maximum of the
  speed over space. The exponent `h` and the time `T` are not computed: the factor
  `2^(501 N / 1000)` is an upper bound, and for `N ≥ 1` and `j > 0` it is the exact factor only
  if `h = 1/1000`. The two times must lie in the interval `(T, 1)`; they are not tied to pulse
  bands: `N` counts halvings of the remaining time `1 - t`, not bands that are kept.

## Implementation notes

The declarations of this module and of `NavierStokes.Experiments.BaseGerm` are in one
namespace, `NavierStokes.Experiments.BandCut`.

That the residual at a point depends only on the germs of the velocity and the pressure is
already in the library: `NavierStokes.ResidualRegularity.residual_congr` at viscosity one and
`NavierStokes.PeriodicLocalization.residual_viscosity_congr` at every viscosity. No regularity
is needed, because every term of the residual is a derivative in the totalized sense of
`fderiv`. This file adds no copy of these lemmas. `residual_cutField_of_lt` applies the second
one to the cut fields, and `selected_lintegral_rpow_residual_eq_top` uses the first on the
interior of `U`. `cutField c u w` is defined as `w + NavierStokesR3.TimeCut.cut c (u - w)`.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Theorem 1.1; Section 2: the residual of the background alone becomes unbounded as `t ↑ 1`;
  Section 3.3: the scale `q^(-3/2-h)`; Proposition 5.5: the base flow; Sections 7 to 9: the waves
  and the corrections; Section 10.4: the rescaling (10.22).
-/

noncomputable section

open Set Filter
open scoped Topology

namespace NavierStokes.Experiments.BandCut

open ProblemStatement CorrectionInitialization
open BaseForce (planePoint angularComponent)
open NavierStokesR3.ResidualLine (selectedBaseVelocity selectedBasePressure)
open NavierStokesR3.ViscosityScaling (scaledVelocity)

/-! ### The corrections cut in time -/

/-- The field `w + c (u - w)` for a function `c` of time: the difference `u - w` is multiplied
by `c (t)`. The field is `u` where `c = 1` and `w` where `c = 0`. With `w` the base flow and `u`
a flow built on it, the corrections `u - w` are kept while `c = 1` and removed once `c = 0`. The
fields are velocities or pressures. -/
def cutField {V : Type*} [AddCommGroup V] [Module ℝ V] (c : ℝ → ℝ) (u w : SpaceTime → V) :
    SpaceTime → V :=
  w + NavierStokesR3.TimeCut.cut c (u - w)

section CutField

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {c : ℝ → ℝ} {z : SpaceTime}

/-- The value of the cut field at a point. -/
theorem cutField_apply (c : ℝ → ℝ) (u w : SpaceTime → V) (z : SpaceTime) :
    cutField c u w z = w z + c z.1 • (u z - w z) :=
  rfl

/-- Where the factor is `1` the cut field is `u`. -/
theorem cutField_of_one (h : c z.1 = 1) (u w : SpaceTime → V) : cutField c u w z = u z := by
  rw [cutField_apply, h, one_smul, add_sub_cancel]

/-- Where the factor is `0` the cut field is `w`. -/
theorem cutField_of_zero (h : c z.1 = 0) (u w : SpaceTime → V) : cutField c u w z = w z := by
  rw [cutField_apply, h, zero_smul, add_zero]

/-- **After the cutoff the cut field is the base field.** If `c` vanishes from `T₂` on, then
`w + c (u - w)` agrees with `w` on a neighbourhood of every point with `t > T₂`. -/
theorem cutField_eventuallyEq {T₂ : ℝ} (h0 : ∀ t : ℝ, T₂ ≤ t → c t = 0) (u w : SpaceTime → V)
    (hz : T₂ < z.1) : cutField c u w =ᶠ[𝓝 z] w := by
  filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds hz] with y hy
  exact cutField_of_zero (h0 y.1 (le_of_lt hy)) u w

/-- **Before the cutoff the cut field is the flow.** If `c = 1` until `T₁`, then `w + c (u - w)`
agrees with `u` on a neighbourhood of every point with `t < T₁`. -/
theorem cutField_eventuallyEq_flow {T₁ : ℝ} (h1 : ∀ t : ℝ, t ≤ T₁ → c t = 1)
    (u w : SpaceTime → V) (hz : z.1 < T₁) : cutField c u w =ᶠ[𝓝 z] u := by
  filter_upwards [(isOpen_lt continuous_fst continuous_const).mem_nhds hz] with y hy
  exact cutField_of_one (h1 y.1 (le_of_lt hy)) u w

/-- **Before the cutoff the cut flow has the residual of the flow.** If `c = 1` until `T₁`, then
at every point with `t < T₁` and at every viscosity `ν` the Navier–Stokes residual of
`(w + c (u - w), π + c (p - π))` is that of `(u, p)`. So where a flow is kept, its force is
kept. No regularity is assumed. -/
theorem residual_cutField_of_lt (ν : ℝ) {T₁ : ℝ} (h1 : ∀ t : ℝ, t ≤ T₁ → c t = 1)
    (u w : VelocityField) (p π : PressureField) (hz : z.1 < T₁) :
    NavierStokesR3.ProblemStatement.navierStokesResidual ν (cutField c u w) (cutField c p π)
        z.1 z.2 =
      NavierStokesR3.ProblemStatement.navierStokesResidual ν u p z.1 z.2 :=
  PeriodicLocalization.residual_viscosity_congr ν (cutField_eventuallyEq_flow h1 u w hz)
    (cutField_eventuallyEq_flow h1 p π hz)

/-- The points after a time `T < 1` are a neighbourhood of the singular point `(1, 0)`. -/
private theorem after_mem_nhds {T : ℝ} (hT : T < 1) :
    {z : SpaceTime | T < z.1} ∈ 𝓝 ((1 : ℝ), (0 : Space)) :=
  (isOpen_lt continuous_const continuous_fst).mem_nhds hT

/-- **The corrections cut in time: the bound on circles, every pressure.** For the profile
`SelectedPrimary` of the construction of Theorem 1.1 and every budget `B` there are a radius `X`
in the active annulus, `c₀ > 0` and `q₀ > 0` such that for every velocity field `u`, every
function `c` of time that vanishes from a time `T₂` on, every pressure `p` and every
`0 < q ≤ q₀` with `q < 1 - T₂`: if `p` is differentiable in space at every point
`planePoint X θ q` of the circle `t = 1 - q`, `r = √(2 q X)`, `z = 0`, then there is an angle
`θ` such that the angular component of the Navier–Stokes residual of `(u_B + c (u - u_B), p)` at
`planePoint X θ q` is at least `c₀ q ^ (-(3/2 + h))` in absolute value. Here
`u_B = selectedBaseVelocity B` and `h = SelectedPrimary.h`. This is
`selected_exists_residual_ge` for the field `cutField c u u_B`, which agrees with `u_B` after
`T₂`. Viscosity one. -/
theorem selected_cutField_exists_residual_ge (B : ℕ) :
    ∃ X ∈ Ioo (NominalConeAssembly.activeLeft SelectedPrimary.nominal)
        (NominalConeAssembly.activeRight SelectedPrimary.nominal),
      ∃ c₀ : ℝ, 0 < c₀ ∧ ∃ q₀ : ℝ, 0 < q₀ ∧
        ∀ (u : VelocityField) (c : ℝ → ℝ) (T₂ : ℝ), (∀ t : ℝ, T₂ ≤ t → c t = 0) →
        ∀ (p : PressureField) (q : ℝ), 0 < q → q ≤ q₀ → q < 1 - T₂ →
          (∀ θ : ℝ, DifferentiableAt ℝ (fun y : Space ↦ p (1 - q, y)) (planePoint X θ q).2) →
          ∃ θ : ℝ, c₀ * q ^ (-(3 / 2 + SelectedPrimary.h)) ≤
            |angularComponent θ (navierStokesResidual (cutField c u (selectedBaseVelocity B)) p
              (planePoint X θ q).1 (planePoint X θ q).2)| := by
  obtain ⟨X, hX, c₀, hc₀, q₀, hq₀, hb⟩ := selected_exists_residual_ge B
  refine ⟨X, hX, c₀, hc₀, q₀, hq₀, fun u c T₂ h0 p q hq hq' hqT hp ↦ ?_⟩
  refine hb (cutField c u (selectedBaseVelocity B)) p q hq hq' (fun θ ↦ ?_) hp
  refine cutField_eventuallyEq h0 u (selectedBaseVelocity B) ?_
  change T₂ < 1 - q
  linarith

/-- **The corrections cut in time: the two-sided bound on circles, the cut pressure.** For the
profile `SelectedPrimary` of the construction of Theorem 1.1 and every budget `B` there are a
radius `X` in the active annulus, `c₀ > 0`, `C` and `q₀ > 0` such that for every velocity field
`u`, every pressure `p`, every function `c` of time that vanishes from a time `T₂` on, every
`0 < q ≤ q₀` with `q < 1 - T₂` and every angle `θ`: the norm of the Navier–Stokes residual of
the flow `(u_B + c (u - u_B), p_B + c (p - p_B))` at `planePoint X θ q` lies between
`c₀ q ^ (-(3/2 + h))` and `C q ^ (-(3/2 + h))`. Here `u_B = selectedBaseVelocity B`,
`p_B = selectedBasePressure B` and `h = SelectedPrimary.h`. After `T₂` this flow is the base
flow, and the bounds are those of the base flow. Viscosity one. Why it matters: for the cut
flow with its own cut pressure the size of the residual after the cut is known from both sides. -/
theorem selected_cutField_residual_bounds (B : ℕ) :
    ∃ X ∈ Ioo (NominalConeAssembly.activeLeft SelectedPrimary.nominal)
        (NominalConeAssembly.activeRight SelectedPrimary.nominal),
      ∃ c₀ C : ℝ, 0 < c₀ ∧ ∃ q₀ : ℝ, 0 < q₀ ∧
        ∀ (u : VelocityField) (p : PressureField) (c : ℝ → ℝ) (T₂ : ℝ),
          (∀ t : ℝ, T₂ ≤ t → c t = 0) → ∀ q : ℝ, 0 < q → q ≤ q₀ → q < 1 - T₂ → ∀ θ : ℝ,
          c₀ * q ^ (-(3 / 2 + SelectedPrimary.h)) ≤
              ‖navierStokesResidual (cutField c u (selectedBaseVelocity B))
                (cutField c p (selectedBasePressure B)) (planePoint X θ q).1
                (planePoint X θ q).2‖ ∧
            ‖navierStokesResidual (cutField c u (selectedBaseVelocity B))
                (cutField c p (selectedBasePressure B)) (planePoint X θ q).1
                (planePoint X θ q).2‖ ≤ C * q ^ (-(3 / 2 + SelectedPrimary.h)) := by
  obtain ⟨X, hX, c₀, C, hc₀, q₀, hq₀, hb⟩ := selected_exists_residual_bounds B
  refine ⟨X, hX, c₀, C, hc₀, q₀, hq₀, fun u p c T₂ h0 q hq hq' hqT θ ↦ ?_⟩
  have hz : T₂ < (planePoint X θ q).1 := by
    change T₂ < 1 - q
    linarith
  exact hb _ _ q hq hq' θ (cutField_eventuallyEq h0 u (selectedBaseVelocity B) hz)
    (cutField_eventuallyEq h0 p (selectedBasePressure B) hz)

variable {T₂ : ℝ} {p : PressureField}

/-- **The corrections cut in time: the residual is not bounded.** Let `u` be any velocity field,
let `c` be a function of time that vanishes from a time `T₂ < 1` on, and let `p` be a pressure
that is differentiable in space at every point with `T₂ < t < 1`. Then for every bound `M` there
is a point with `T₂ < t < 1` where the Navier–Stokes residual of `(u_B + c (u - u_B), p)`
exceeds `M`, with `u_B = selectedBaseVelocity B`. Viscosity one. -/
theorem selected_cutField_residual_unbounded (B : ℕ) (u : VelocityField) (hT₂ : T₂ < 1)
    (h0 : ∀ t : ℝ, T₂ ≤ t → c t = 0)
    (hp : ∀ z : SpaceTime, T₂ < z.1 → z.1 < 1 →
      DifferentiableAt ℝ (fun y : Space ↦ p (z.1, y)) z.2) (M : ℝ) :
    ∃ z : SpaceTime, T₂ < z.1 ∧ z.1 < 1 ∧
      M < ‖navierStokesResidual (cutField c u (selectedBaseVelocity B)) p z.1 z.2‖ := by
  obtain ⟨z, hz, ht, hM⟩ := selected_residual_unbounded B (after_mem_nhds hT₂)
    (fun _ hz _ ↦ cutField_eventuallyEq h0 u (selectedBaseVelocity B) hz) hp M
  exact ⟨z, hz, ht, hM⟩

/-- **The corrections cut in time: no force that is continuous at the singular point.** Let `u`
be any velocity field (for example the velocity of a flow of Theorem 1.1), let `c` be a function
of time that vanishes from a time `T₂ < 1` on, and let `p` be a pressure that is differentiable
in space at every point with `T₂ < t < 1`. Then no function `f` that equals the Navier–Stokes
residual of `(u_B + c (u - u_B), p)` at the points with `T₂ < t < 1` is continuous at the
singular point `(1, 0)`, with `u_B = selectedBaseVelocity B`. Viscosity one. The hypothesis on
the pressure holds for the zero pressure, for the pressure `p_B + c (π - p_B)` with any `π`,
which is the base pressure from `T₂` on (as in `selected_cutField_stop`), and for `0 ≤ T₂`
for the pressure of every flow with the properties of Theorem 1.1
(`NavierStokesR3.ResidualLine.candidate_regular`).
Why it matters: the hypothesis of `selected_force_not_continuousAt` is met by a cut of any
field, for instance of a flow of Theorem 1.1. Once the corrections are switched off, no force
that is continuous at the singular point sustains the field.
Proof idea: after `T₂` the cut field is the base velocity (`cutField_eventuallyEq`). -/
theorem selected_cutField_force_not_continuousAt (B : ℕ) (u : VelocityField) (hT₂ : T₂ < 1)
    (h0 : ∀ t : ℝ, T₂ ≤ t → c t = 0) {f : VelocityField}
    (hp : ∀ z : SpaceTime, T₂ < z.1 → z.1 < 1 →
      DifferentiableAt ℝ (fun y : Space ↦ p (z.1, y)) z.2)
    (hf : ∀ z : SpaceTime, T₂ < z.1 → z.1 < 1 →
      navierStokesResidual (cutField c u (selectedBaseVelocity B)) p z.1 z.2 = f z) :
    ¬ ContinuousAt f ((1 : ℝ), (0 : Space)) :=
  selected_force_not_continuousAt B (after_mem_nhds hT₂)
    (fun _ hz _ ↦ cutField_eventuallyEq h0 u (selectedBaseVelocity B) hz) hp hf

/-- **The corrections cut in time, at every viscosity: no force that is continuous at the
singular point.** Let `ν > 0`, let `u` be any velocity field (for example the velocity of a flow
of Theorem 1.1 at viscosity `ν`), let `c` be a function of time that vanishes from a time
`T₂ < 1` on, and let `p` be a pressure that is differentiable in space at every point with
`T₂ < t < 1` (for example the zero pressure). Then no function `f` that equals the
Navier–Stokes residual of `(w + c (u - w), p)` at viscosity `ν` at the points with `T₂ < t < 1`
is continuous at the singular point `(1, 0)`. Here `w = scaledVelocity ν (selectedBaseVelocity B)`
is the base velocity of the construction rescaled to the viscosity `ν`. This shows that the
hypothesis of the statements at viscosity `ν` can be met. Proof idea: after `T₂` the cut field
is the rescaled base velocity; then `selected_force_not_continuousAt_at_viscosity`. -/
theorem selected_cutField_force_not_continuousAt_at_viscosity (B : ℕ) {ν : ℝ} (hν : 0 < ν)
    (u : VelocityField) (hT₂ : T₂ < 1) (h0 : ∀ t : ℝ, T₂ ≤ t → c t = 0) {f : VelocityField}
    (hp : ∀ z : SpaceTime, T₂ < z.1 → z.1 < 1 →
      DifferentiableAt ℝ (fun y : Space ↦ p (z.1, y)) z.2)
    (hf : ∀ z : SpaceTime, T₂ < z.1 → z.1 < 1 →
      NavierStokesR3.ProblemStatement.navierStokesResidual ν
        (cutField c u (scaledVelocity ν (selectedBaseVelocity B))) p z.1 z.2 = f z) :
    ¬ ContinuousAt f ((1 : ℝ), (0 : Space)) :=
  selected_force_not_continuousAt_at_viscosity B hν (after_mem_nhds hT₂)
    (fun _ hz _ ↦ cutField_eventuallyEq h0 u _ hz) hp hf

/-- **The corrections cut in time: the speed at the origin still blows up.** Let `u` be any
velocity field and let `c` be a function of time that vanishes from a time `T₂ < 1` on. Then the
speed of `u_B + c (u - u_B)` at the origin tends to infinity as `t ↑ 1`, with
`u_B = selectedBaseVelocity B`: from `T₂` on the field is the base velocity, whose speed at the
origin tends to infinity (`AnnularSlowBase.axis_tendsto`). Why it matters: the cut field still
blows up at the origin. What the cut loses is the smooth force, not the blowup of the speed. -/
theorem selected_cutField_axis_tendsto (B : ℕ) (u : VelocityField) (hT₂ : T₂ < 1)
    (h0 : ∀ t : ℝ, T₂ ≤ t → c t = 0) :
    Tendsto (fun t : ℝ ↦ ‖cutField c u (selectedBaseVelocity B) (t, 0)‖) (𝓝[<] 1) atTop := by
  refine (AnnularSlowBase.axis_tendsto SelectedPrimary.certificate SelectedPrimary.modulation
    SelectedPrimary.upper B).congr' ?_
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hT₂)] with t ht
  rw [cutField_of_zero (z := ((t, 0) : SpaceTime)) (h0 t (mem_Ioi.1 ht).le) u]

/-- **A flow of Theorem 1.1 cut in time toward the base flow.** Let `(u, p)` be a flow
with the properties of Theorem 1.1 at viscosity one, with force `f`, and let `T₁ < T₂ < 1`. Let
`ũ = u_B + c (u - u_B)` and `p̃ = p_B + c (p - p_B)` with the base flow
`u_B = selectedBaseVelocity B`, `p_B = selectedBasePressure B` and the smooth cutoff
`c = TimeCut.stop T₁ T₂`, which is `1` until `T₁` and `0` from `T₂` on. So `(ũ, p̃)` is `(u, p)`
until `T₁` and the base flow from `T₂` on (`cutField_of_one`, `cutField_of_zero`). Then:

* at every point with `0 < t < T₁` the Navier–Stokes residual of `(ũ, p̃)` is the force `f`;
* no function `g` that equals the Navier–Stokes residual of `(ũ, p̃)` at the points with
  `T₂ < t < 1` is continuous at the singular point `(1, 0)`.

Viscosity one. Flows with these properties exist
(`NavierStokesR3.selected_candidate_one_core`). For the size of the residual after `T₂` see
`selected_cutField_residual_bounds`, and for other pressures see
`selected_cutField_force_not_continuousAt`.
Why it matters: it is the thought experiment for a cut in time, for every flow of Theorem 1.1
at viscosity one. The cut flow keeps the force of the flow until `T₁`, and from `T₂` on it
needs a force that is not continuous at the singular point.
Proof idea: before `T₁` the cut flow is the flow (`residual_cutField_of_lt`). After `T₂` it is
the base flow, whose pressure is smooth, so `selected_cutField_force_not_continuousAt` applies. -/
@[answers truncation : family]
theorem selected_cutField_stop (B : ℕ) {u f : VelocityField} {p : PressureField}
    {K : Set Space} (hc : NavierStokesR3.ProblemStatement.CandidateProperties 1 u p f K)
    {T₁ T₂ : ℝ} (h12 : T₁ < T₂) (h2 : T₂ < 1) :
    (∀ z : SpaceTime, 0 < z.1 → z.1 < T₁ →
      navierStokesResidual
        (cutField (NavierStokesR3.TimeCut.stop T₁ T₂) u (selectedBaseVelocity B))
        (cutField (NavierStokesR3.TimeCut.stop T₁ T₂) p (selectedBasePressure B)) z.1 z.2 =
          f z) ∧
      ∀ g : VelocityField, (∀ z : SpaceTime, T₂ < z.1 → z.1 < 1 →
        navierStokesResidual
          (cutField (NavierStokesR3.TimeCut.stop T₁ T₂) u (selectedBaseVelocity B))
          (cutField (NavierStokesR3.TimeCut.stop T₁ T₂) p (selectedBasePressure B)) z.1 z.2 =
            g z) → ¬ ContinuousAt g ((1 : ℝ), (0 : Space)) := by
  have h1 : ∀ t : ℝ, t ≤ T₁ → NavierStokesR3.TimeCut.stop T₁ T₂ t = 1 := fun t ht ↦
    NavierStokesR3.TimeCut.stop_eq_one h12 ht
  have h0 : ∀ t : ℝ, T₂ ≤ t → NavierStokesR3.TimeCut.stop T₁ T₂ t = 0 := fun t ht ↦
    NavierStokesR3.TimeCut.stop_eq_zero h12 ht
  refine ⟨fun z hz0 hz1 ↦ ?_, fun g hg ↦ ?_⟩
  · rw [← NavierStokesR3.ProblemStatement.residual_at_viscosity_one,
      residual_cutField_of_lt 1 h1 u (selectedBaseVelocity B) p (selectedBasePressure B) hz1]
    exact hc.navier_stokes z.1 ⟨hz0, hz1.trans (h12.trans h2)⟩ z.2
  · refine selected_cutField_force_not_continuousAt B u h2 h0 (fun z hz ht ↦ ?_) hg
    have hs : (fun y : Space ↦ cutField (NavierStokesR3.TimeCut.stop T₁ T₂) p
        (selectedBasePressure B) (z.1, y)) = fun y : Space ↦ selectedBasePressure B (z.1, y) :=
      funext fun y ↦ cutField_of_zero (z := ((z.1, y) : SpaceTime)) (h0 z.1 hz.le) p
        (selectedBasePressure B)
    rw [hs]
    exact ResidualStability.spatialSlice_differentiable BaseResidual.past_isOpen
      (AnnularSlowBase.pressure_smooth _ _ _ B) (⟨ht, mem_univ _⟩ : z ∈ BaseResidual.past)

end CutField

/-! ### The corrections cut at a similarity scale -/

/-- The field `w + c (q) (u - w)` for a function `c` of the similarity scale
`q = PhysicalWaveSum.physicalQ h`: the difference `u - w` is multiplied by `c (q)`. The field is
`u` where `c (q) = 1` and `w` where `c (q) = 0`. The band `n` of the construction is the strip
`Q_n / 2 < q < 2 Q_n` with `Q_n = 2⁻ⁿ`. With `w` the base flow, `u` a flow built on it and `c`
equal to `0` for `q ≤ Q_N / 2` and to `1` for `q ≥ Q_N`, this removes the whole correction where
`q ≤ Q_N / 2` and keeps it where `q ≥ Q_N`; in between the correction is multiplied by `c`. The
bands overlap, so this is not an exact truncation of the sum over the bands. No condition on
`c` is part of the definition. -/
def scaleCut {V : Type*} [AddCommGroup V] [Module ℝ V] (h : ℝ) (c : ℝ → ℝ)
    (u w : SpaceTime → V) : SpaceTime → V :=
  fun z ↦ w z + c (PhysicalWaveSum.physicalQ h z) • (u z - w z)

section ScaleCut

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {h : ℝ} {c : ℝ → ℝ} {z : SpaceTime}

/-- **Below the cutoff scale the cut field is the base field.** For `0 < h < 1/2`, if `c`
vanishes for `q ≤ Q₀`, then `w + c (q) (u - w)` agrees with `w` on a neighbourhood of every point
with `t < 1` and similarity scale `q < Q₀`. -/
theorem scaleCut_eventuallyEq (hh : 0 < h) (hh1 : h < 1 / 2) {Q₀ : ℝ}
    (h0 : ∀ q : ℝ, q ≤ Q₀ → c q = 0) (u w : SpaceTime → V) (ht : z.1 < 1)
    (hz : PhysicalWaveSum.physicalQ h z < Q₀) : scaleCut h c u w =ᶠ[𝓝 z] w := by
  have hc := (PhysicalWaveSum.physicalQ_smoothAt hh hh1 (w := z) ht).continuousAt
  filter_upwards [hc.eventually (gt_mem_nhds hz)] with y hy
  simp only [scaleCut, h0 _ (le_of_lt hy), zero_smul, add_zero]

/-- **Above the cutoff scale the cut field is the flow.** For `0 < h < 1/2`, if `c = 1` for
`q ≥ Q₁`, then `w + c (q) (u - w)` agrees with `u` on a neighbourhood of every point with `t < 1`
and similarity scale `q > Q₁`. Why it matters: with `scaleCut_eventuallyEq` this says what the cut
is. Proof idea: the similarity scale is continuous at the points with `t < 1`. -/
theorem scaleCut_eventuallyEq_flow (hh : 0 < h) (hh1 : h < 1 / 2) {Q₁ : ℝ}
    (h1 : ∀ q : ℝ, Q₁ ≤ q → c q = 1) (u w : SpaceTime → V) (ht : z.1 < 1)
    (hz : Q₁ < PhysicalWaveSum.physicalQ h z) : scaleCut h c u w =ᶠ[𝓝 z] u := by
  have hc := (PhysicalWaveSum.physicalQ_smoothAt hh hh1 (w := z) ht).continuousAt
  filter_upwards [hc.eventually (lt_mem_nhds hz)] with y hy
  simp only [scaleCut, h1 _ (le_of_lt hy), one_smul, add_sub_cancel]

/-- For `0 < h < 1/2` and `Q₀ > 0` the points with `t < 1` of a neighbourhood of the singular
point `(1, 0)` have similarity scale below `Q₀`. -/
theorem exists_nhds_scale_lt (hh : 0 < h) (hh1 : h < 1 / 2) {Q₀ : ℝ} (hQ : 0 < Q₀) :
    ∃ U ∈ 𝓝 ((1 : ℝ), (0 : Space)), ∀ z ∈ U, z.1 < 1 → PhysicalWaveSum.physicalQ h z < Q₀ := by
  have ht := AnnularEndpoint.physicalQ_tendsto_zero hh hh1 (x := (0 : Space)) rfl
  obtain ⟨U, hU, hsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1
    (ht.eventually (gt_mem_nhds hQ))
  exact ⟨U, hU, fun z hz ht ↦ hsub ⟨hz, ⟨ht, mem_univ _⟩⟩⟩

variable {Q₀ : ℝ} {p : PressureField}

/-- **The whole correction removed below a similarity scale: no force that is continuous at the
singular point.** Let
`u` be any velocity field (for example the velocity of a flow of Theorem 1.1), let `c` be a
function of the similarity scale that vanishes for `q ≤ Q₀`, `Q₀ > 0`, and let `p` be a pressure
that is differentiable in space at every point with `t < 1`. Then no function `f` that equals the
Navier–Stokes residual of `(u_B + c (q) (u - u_B), p)` at the points with `t < 1` and similarity
scale `q < Q₀` is continuous at the singular point `(1, 0)`, with `u_B = selectedBaseVelocity B`
and `q` the similarity scale of the construction. Viscosity one.
Why it matters: this is the cut in the variable of the pulse bands. If the whole correction is
removed below a similarity scale, however small, no force that is continuous at the singular
point sustains the field, for any pressure.
Proof idea: near the singular point and before time one the similarity scale is small
(`exists_nhds_scale_lt`), so the cut field is the base velocity there (`scaleCut_eventuallyEq`). -/
@[answers truncation : family]
theorem selected_scaleCut_force_not_continuousAt (B : ℕ) (u : VelocityField) (hQ : 0 < Q₀)
    (h0 : ∀ q : ℝ, q ≤ Q₀ → c q = 0) {f : VelocityField}
    (hp : ∀ z : SpaceTime, z.1 < 1 → DifferentiableAt ℝ (fun y : Space ↦ p (z.1, y)) z.2)
    (hf : ∀ z : SpaceTime, z.1 < 1 → PhysicalWaveSum.physicalQ SelectedPrimary.h z < Q₀ →
      navierStokesResidual (scaleCut SelectedPrimary.h c u (selectedBaseVelocity B)) p z.1 z.2 =
        f z) :
    ¬ ContinuousAt f ((1 : ℝ), (0 : Space)) := by
  have hh := SelectedPrimary.outgoing.data.h_pos
  have hh1 := SelectedPrimary.outgoing.data.h_lt_half
  obtain ⟨U, hU, hsub⟩ := exists_nhds_scale_lt hh hh1 hQ
  exact selected_force_not_continuousAt B hU
    (fun z hz ht ↦ scaleCut_eventuallyEq hh hh1 h0 u (selectedBaseVelocity B) ht (hsub z hz ht))
    (fun z _ ht ↦ hp z ht) (fun z hz ht ↦ hf z ht (hsub z hz ht))

/-- **The whole correction removed below a similarity scale: not a flow of Theorem 1.1.** Let `u`
be any velocity
field and let `c` be a function of the similarity scale that vanishes for `q ≤ Q₀`, `Q₀ > 0`.
Then for every pressure `p`, every force `f` and every set `K` the fields
`u_B + c (q) (u - u_B)`, `p`, `f` do not have the properties of Theorem 1.1 at viscosity one.
Why it matters: a flow of Theorem 1.1 cut below a similarity scale is no flow of Theorem 1.1.
Proof idea: as for `selected_scaleCut_force_not_continuousAt`, with `selected_not_candidate`. -/
theorem selected_scaleCut_not_candidate (B : ℕ) (u : VelocityField) (hQ : 0 < Q₀)
    (h0 : ∀ q : ℝ, q ≤ Q₀ → c q = 0) (p : PressureField) (f : VelocityField) (K : Set Space) :
    ¬ NavierStokesR3.ProblemStatement.CandidateProperties 1
      (scaleCut SelectedPrimary.h c u (selectedBaseVelocity B)) p f K := by
  have hh := SelectedPrimary.outgoing.data.h_pos
  have hh1 := SelectedPrimary.outgoing.data.h_lt_half
  obtain ⟨U, hU, hsub⟩ := exists_nhds_scale_lt hh hh1 hQ
  exact selected_not_candidate B hU
    (fun z hz ht ↦ scaleCut_eventuallyEq hh hh1 h0 u (selectedBaseVelocity B) ht (hsub z hz ht))
    p f K

/-- **The whole correction removed below a similarity scale: the speed at the origin still blows
up.** Let `u` be any
velocity field and let `c` be a function of the similarity scale that vanishes for `q ≤ Q₀`,
`Q₀ > 0`. Then the speed of `u_B + c (q) (u - u_B)` at the origin tends to infinity as `t ↑ 1`.
Why it matters: the blowup of the speed at the origin survives this cut. At the origin it is
the blowup of the base flow, not of the waves and the corrections.
Proof idea: at the origin the similarity scale tends to zero as `t ↑ 1`, so the cut field is
the base velocity there, whose speed tends to infinity (`AnnularSlowBase.axis_tendsto`). -/
@[answers truncation : family]
theorem selected_scaleCut_axis_tendsto (B : ℕ) (u : VelocityField) (hQ : 0 < Q₀)
    (h0 : ∀ q : ℝ, q ≤ Q₀ → c q = 0) :
    Tendsto (fun t : ℝ ↦ ‖scaleCut SelectedPrimary.h c u (selectedBaseVelocity B) (t, 0)‖)
      (𝓝[<] 1) atTop := by
  have hh := SelectedPrimary.outgoing.data.h_pos
  have hh1 := SelectedPrimary.outgoing.data.h_lt_half
  refine (AnnularSlowBase.axis_tendsto SelectedPrimary.certificate SelectedPrimary.modulation
    SelectedPrimary.upper B).congr' ?_
  filter_upwards [(AxisPreservation.physicalQ_origin_tendsto hh hh1).eventually
    (gt_mem_nhds hQ)] with t ht
  simp only [scaleCut, h0 _ (le_of_lt ht), zero_smul, add_zero]

end ScaleCut

/-! ### The speed at the origin between two times -/

section Speed

variable {u : VelocityField} {j t₁ t₂ : ℝ}

/-- **The ratio of the speeds at the origin.** Let `j ≥ 0`, let `a` be real and let
`t₁, t₂ < 1`. If `u (t, 0) = j (1 - t)^(-a) e_z` at `t = t₁` and at `t = t₂`, then
`‖u (t₂, 0)‖ = ((1 - t₁) / (1 - t₂))^a ‖u (t₁, 0)‖`.
Why it matters: the growth of the speed at the origin depends only on the ratio of the
remaining times. Proof idea: the norm of `j (1 - t)^(-a) e_z` is `j (1 - t)^(-a)`. -/
theorem speed_ratio {a : ℝ} (hj : 0 ≤ j) (h₁ : t₁ < 1) (h₂ : t₂ < 1)
    (ho₁ : u (t₁, 0) = (j * (1 - t₁) ^ (-a)) • coordinateVector 2)
    (ho₂ : u (t₂, 0) = (j * (1 - t₂) ^ (-a)) • coordinateVector 2) :
    ‖u (t₂, 0)‖ = ((1 - t₁) / (1 - t₂)) ^ a * ‖u (t₁, 0)‖ := by
  have hτ₁ : 0 < 1 - t₁ := sub_pos.2 h₁
  have hτ₂ : 0 < 1 - t₂ := sub_pos.2 h₂
  have hnorm : ‖coordinateVector 2‖ = 1 := by simp [coordinateVector]
  have hn : ∀ t : ℝ, t < 1 →
      ‖(j * (1 - t) ^ (-a)) • coordinateVector 2‖ = j * (1 - t) ^ (-a) := fun t ht ↦ by
    rw [norm_smul, hnorm, mul_one, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg hj (Real.rpow_nonneg (sub_pos.2 ht).le _))]
  rw [ho₁, ho₂, hn t₁ h₁, hn t₂ h₂]
  calc j * (1 - t₂) ^ (-a)
      = (1 - t₁) ^ a * (1 - t₁) ^ (-a) * (j * (1 - t₂) ^ (-a)) := by
        rw [← Real.rpow_add hτ₁, add_neg_cancel, Real.rpow_zero, one_mul]
    _ = ((1 - t₁) / (1 - t₂)) ^ a * (j * (1 - t₁) ^ (-a)) := by
        rw [Real.div_rpow hτ₁.le hτ₂.le, div_eq_mul_inv, ← Real.rpow_neg hτ₂.le]
        ring

/-- **The speed at the origin after `N` halvings of `1 - t`.** Let `j ≥ 0`, `0 ≤ h ≤ 1/1000`
and `t₁ < 1`, and let `1 - t₂ = (1 - t₁) / 2^N` for a natural number `N`. If
`u (t, 0) = j (1 - t)^(-(1/2 + h)) e_z` at `t = t₁` and at `t = t₂`, then
`‖u (t₂, 0)‖ = 2^(N (1/2 + h)) ‖u (t₁, 0)‖`, and so
`2^(N/2) ‖u (t₁, 0)‖ ≤ ‖u (t₂, 0)‖ ≤ 2^(501 N / 1000) ‖u (t₁, 0)‖`. The powers of two are real
powers. The upper bound is the exact factor only if `h = 1/1000`, `N = 0` or `u (t₁, 0) = 0`.
Why it matters: it turns the exact velocity at the origin into a rate. Each halving of the
remaining time `1 - t` multiplies the speed there by `2^(1/2 + h)`, a factor between `2^(1/2)`
and `2^(501/1000)`.
Proof idea: `speed_ratio` with the ratio `2^N`, and `0 ≤ h ≤ 1/1000` for the two bounds. -/
@[answers truncation : lemma]
theorem speed_halvings {h : ℝ} {N : ℕ} (hj : 0 ≤ j) (hh : 0 ≤ h) (hh' : h ≤ 1 / 1000)
    (h₁ : t₁ < 1) (hN : 1 - t₂ = (1 - t₁) / 2 ^ N)
    (ho₁ : u (t₁, 0) = (j * (1 - t₁) ^ (-(1 / 2 + h))) • coordinateVector 2)
    (ho₂ : u (t₂, 0) = (j * (1 - t₂) ^ (-(1 / 2 + h))) • coordinateVector 2) :
    ‖u (t₂, 0)‖ = (2 : ℝ) ^ ((N : ℝ) * (1 / 2 + h)) * ‖u (t₁, 0)‖ ∧
      (2 : ℝ) ^ ((N : ℝ) / 2) * ‖u (t₁, 0)‖ ≤ ‖u (t₂, 0)‖ ∧
      ‖u (t₂, 0)‖ ≤ (2 : ℝ) ^ (501 / 1000 * (N : ℝ)) * ‖u (t₁, 0)‖ := by
  have hτ₁ : 0 < 1 - t₁ := sub_pos.2 h₁
  have hτ₂ : 0 < 1 - t₂ := by
    rw [hN]
    exact div_pos hτ₁ (pow_pos two_pos N)
  have hratio : (1 - t₁) / (1 - t₂) = 2 ^ N := by rw [hN, div_div_cancel₀ hτ₁.ne']
  have key : ‖u (t₂, 0)‖ = (2 : ℝ) ^ ((N : ℝ) * (1 / 2 + h)) * ‖u (t₁, 0)‖ := by
    rw [speed_ratio hj h₁ (sub_pos.1 hτ₂) ho₁ ho₂, hratio, Real.rpow_mul zero_le_two,
      Real.rpow_natCast]
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  refine ⟨key, ?_, ?_⟩
  · rw [key]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le one_le_two
      (by linarith [mul_nonneg hN0 hh])) (norm_nonneg _)
  · rw [key]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le one_le_two
      (by linarith [mul_le_mul_of_nonneg_left hh' hN0])) (norm_nonneg _)

/-- **The speed at the origin of a flow with `RefinedProperties`.** For every velocity `u` with
`NavierStokesR3.RefinedProperties u p f` there are `0 < h ≤ 1/1000`, `j > 0` and `T < 1` such
that:

* `u (t, 0) = j (1 - t)^(-(1/2 + h)) e_z` for `T < t < 1` (the field `origin`);
* `‖u (t₂, 0)‖ = ((1 - t₁) / (1 - t₂))^(1/2 + h) ‖u (t₁, 0)‖` for all `t₁`, `t₂` in `(T, 1)`;
* if `T < t₁ < 1` and `1 - t₂ = (1 - t₁) / 2^N` for a natural number `N`, then
  `‖u (t₂, 0)‖ = 2^(N (1/2 + h)) ‖u (t₁, 0)‖` and
  `2^(N/2) ‖u (t₁, 0)‖ ≤ ‖u (t₂, 0)‖ ≤ 2^(501 N / 1000) ‖u (t₁, 0)‖` (real powers).

So when `1 - t` has shrunk by the factor `2^(-N)`, the speed at the origin has grown by the
factor `2^(N (1/2 + h))`. The factor `2^(501 N / 1000)` is an upper bound; for `N ≥ 1` it is the
exact factor only if `h = 1/1000`. The numbers `h`, `j`, `T` are not computed. Fields with
`RefinedProperties` exist at every viscosity `ν > 0` (`NavierStokesR3.breakdown_refined`).
Proof idea: the field `origin` of `RefinedProperties` gives the velocity at the origin; then
`speed_ratio` and `speed_halvings`. -/
theorem refined_speed {f : VelocityField} {p : PressureField}
    (r : NavierStokesR3.RefinedProperties u p f) :
    ∃ h j : ℝ, 0 < h ∧ h ≤ 1 / 1000 ∧ 0 < j ∧ ∃ T : ℝ, T < 1 ∧
      (∀ t : ℝ, T < t → t < 1 →
        u (t, 0) = (j * (1 - t) ^ (-(1 / 2 + h))) • coordinateVector 2) ∧
      (∀ t₁ t₂ : ℝ, T < t₁ → t₁ < 1 → T < t₂ → t₂ < 1 →
        ‖u (t₂, 0)‖ = ((1 - t₁) / (1 - t₂)) ^ (1 / 2 + h) * ‖u (t₁, 0)‖) ∧
      ∀ (t₁ t₂ : ℝ) (N : ℕ), T < t₁ → t₁ < 1 → 1 - t₂ = (1 - t₁) / 2 ^ N →
        ‖u (t₂, 0)‖ = (2 : ℝ) ^ ((N : ℝ) * (1 / 2 + h)) * ‖u (t₁, 0)‖ ∧
          (2 : ℝ) ^ ((N : ℝ) / 2) * ‖u (t₁, 0)‖ ≤ ‖u (t₂, 0)‖ ∧
          ‖u (t₂, 0)‖ ≤ (2 : ℝ) ^ (501 / 1000 * (N : ℝ)) * ‖u (t₁, 0)‖ := by
  obtain ⟨h, j, hh, hh', hj, T, hT, ho⟩ := r.origin
  refine ⟨h, j, hh, hh', hj, T, hT, ho, fun t₁ t₂ hT₁ h₁ hT₂ h₂ ↦
    speed_ratio hj.le h₁ h₂ (ho t₁ hT₁ h₁) (ho t₂ hT₂ h₂), fun t₁ t₂ N hT₁ h₁ hN ↦ ?_⟩
  have hτ₁ : 0 < 1 - t₁ := sub_pos.2 h₁
  have hτ₂ : 0 < 1 - t₂ := by
    rw [hN]
    exact div_pos hτ₁ (pow_pos two_pos N)
  have hle : 1 - t₂ ≤ 1 - t₁ := by
    rw [hN]
    exact div_le_self hτ₁.le (one_le_pow₀ one_le_two)
  exact speed_halvings hj.le hh.le hh' h₁ hN (ho t₁ hT₁ h₁)
    (ho t₂ (by linarith) (by linarith))

/-- **The flow of Theorem 1.1: the speed at the origin after `N` halvings of `1 - t`.** For
every viscosity `ν > 0` there are a velocity `u`, a pressure, a force and a compact set with the
properties of Theorem 1.1, and `0 < h ≤ 1/1000` and `T < 1`, such that for every `T < t₁ < 1`,
every natural number `N` and the time `t₂` with `1 - t₂ = (1 - t₁) / 2^N`:
`‖u (t₂, 0)‖ = 2^(N (1/2 + h)) ‖u (t₁, 0)‖` and
`2^(N/2) ‖u (t₁, 0)‖ ≤ ‖u (t₂, 0)‖ ≤ 2^(501 N / 1000) ‖u (t₁, 0)‖` (real powers). This is
`refined_speed` for the fields of `NavierStokesR3.breakdown_refined`. Why it matters: the
hypothesis of `refined_speed` holds for a flow of Theorem 1.1, at every `ν > 0`. Proof idea: apply
`refined_speed` to the fields of `NavierStokesR3.breakdown_refined`. -/
theorem exists_flow_speed_halvings (ν : ℝ) (hν : 0 < ν) :
    ∃ u : VelocityField, ∃ p : PressureField, ∃ f : VelocityField, ∃ K : Set Space,
      NavierStokesR3.ProblemStatement.CandidateProperties ν u p f K ∧
      ∃ h : ℝ, 0 < h ∧ h ≤ 1 / 1000 ∧ ∃ T : ℝ, T < 1 ∧
        ∀ (t₁ t₂ : ℝ) (N : ℕ), T < t₁ → t₁ < 1 → 1 - t₂ = (1 - t₁) / 2 ^ N →
          ‖u (t₂, 0)‖ = (2 : ℝ) ^ ((N : ℝ) * (1 / 2 + h)) * ‖u (t₁, 0)‖ ∧
            (2 : ℝ) ^ ((N : ℝ) / 2) * ‖u (t₁, 0)‖ ≤ ‖u (t₂, 0)‖ ∧
            ‖u (t₂, 0)‖ ≤ (2 : ℝ) ^ (501 / 1000 * (N : ℝ)) * ‖u (t₁, 0)‖ := by
  obtain ⟨u, p, f, K, hc, -, hr⟩ := NavierStokesR3.breakdown_refined ν hν
  obtain ⟨h, j, hh, hh', -, T, hT, -, -, hb⟩ := refined_speed hr
  exact ⟨u, p, f, K, hc, h, hh, hh', T, hT, hb⟩

end Speed

/-! ### The moments of the force of a field that is the base velocity near the singular point -/

section Lebesgue

open MeasureTheory
open scoped ENNReal

variable {u : VelocityField} {p : PressureField} {U : Set SpaceTime} {c : ℝ → ℝ}

/-- **Divergent moments of the force of a field that is the base velocity near the singular
point, for every pressure with `C¹` space slices.** Let `U` be a neighbourhood of the singular
point `(1, 0)`, let the velocity `u` agree with `u_B = selectedBaseVelocity B` near every point
of `U` with `t < 1`, and let the space slices of the pressure `p` be `C¹` at these points. Then
for every
`a ≥ (5/2 - h) / (3/2 + h)`, `h = SelectedPrimary.h`, and every `T₀ < 1` the integral of the
`a`-th power of the Navier–Stokes residual of `(u, p)` over the points of `U` with
`T₀ < t < 1`, taken first over the slice of `U` at the time `t` and then over `t`, is infinite.
Viscosity one. This is `Circulation.lintegral_slice_residual_eq_top_of_eventuallyEq` for the
profile of the construction.
Why it matters: for these fields the force is not only unbounded: its moments near the singular
point are infinite above a threshold below `5/3`, for every pressure with `C¹` space slices. -/
@[answers truncation : family]
theorem selected_lintegral_residual_eq_top (B : ℕ) (hU : U ∈ 𝓝 ((1 : ℝ), (0 : Space)))
    (hu : ∀ z ∈ U, z.1 < 1 → u =ᶠ[𝓝 z] selectedBaseVelocity B)
    (hp : ∀ z ∈ U, z.1 < 1 → ContDiffAt ℝ 1 (fun y : Space ↦ p (z.1, y)) z.2) {a : ℝ}
    (ha : (5 / 2 - SelectedPrimary.h) / (3 / 2 + SelectedPrimary.h) ≤ a) {T₀ : ℝ}
    (hT₀ : T₀ < 1) :
    ∫⁻ t in Ioo T₀ 1, ∫⁻ x in {x : Space | (t, x) ∈ U},
      ‖navierStokesResidual u p t x‖ₑ ^ a = ∞ :=
  Circulation.lintegral_slice_residual_eq_top_of_eventuallyEq SelectedPrimary.certificate
    SelectedPrimary.modulation SelectedPrimary.profile.fullTrueCone SelectedPrimary.upper B u p
    hU hu hp ha hT₀

/-- **The norms `L^a` in time of `L^b` in space of the force, whatever the pressure.** Let `U` be
a neighbourhood of the singular point, let `u` agree with `u_B = selectedBaseVelocity B` near
every point of `U` with `t < 1`, and let the space slices of the pressure `p` be `C¹` at these
points. For real `a > 0` and `b ≥ 1` with `a ((3/2 + h) - (3/2 - h) / b) ≥ 1`,
`h = SelectedPrimary.h`, and every `T₀ < 1` the lower integral over `(T₀, 1)` of the `a`-th power
of `(∫ ‖R‖ ^ b) ^ (1 / b)` is infinite, where `R` is the Navier–Stokes residual of `(u, p)` and
the inner integral is the lower integral over the slice of `U` at the time `t`. Viscosity one.
No measurability of the residual or of its dependence on time is assumed. For `a < 1` the
quantity is a quasi-norm. Why it matters: it covers the mixed norms of a force, with separate
exponents in time and in space. Proof idea: `Circulation.lintegral_rpow_slice_residual_eq_top`
on the interior of `U`, where the residual of `(u, p)` is that of `(u_B, p)`. -/
theorem selected_lintegral_rpow_residual_eq_top (B : ℕ) (hU : U ∈ 𝓝 ((1 : ℝ), (0 : Space)))
    (hu : ∀ z ∈ U, z.1 < 1 → u =ᶠ[𝓝 z] selectedBaseVelocity B)
    (hp : ∀ z ∈ U, z.1 < 1 → ContDiffAt ℝ 1 (fun y : Space ↦ p (z.1, y)) z.2) {a b : ℝ}
    (ha : 0 < a) (hb : 1 ≤ b)
    (hcrit : 1 ≤ a * (3 / 2 + SelectedPrimary.h - (3 / 2 - SelectedPrimary.h) / b)) {T₀ : ℝ}
    (hT₀ : T₀ < 1) :
    ∫⁻ t in Ioo T₀ 1, ((∫⁻ x in {x : Space | (t, x) ∈ U},
      ‖navierStokesResidual u p t x‖ₑ ^ b) ^ (1 / b)) ^ a = ∞ := by
  have hbase := Circulation.lintegral_rpow_slice_residual_eq_top SelectedPrimary.certificate
    SelectedPrimary.modulation SelectedPrimary.profile.fullTrueCone SelectedPrimary.upper B p
    (interior_mem_nhds.2 hU) (fun z hz hz1 ↦ hp z (interior_subset hz) hz1) ha hb hcrit hT₀
  refine top_le_iff.1 (hbase.ge.trans (setLIntegral_mono' measurableSet_Ioo fun t ht ↦ ?_))
  refine ENNReal.rpow_le_rpow (ENNReal.rpow_le_rpow ?_
    (one_div_nonneg.2 (zero_le_one.trans hb))) ha.le
  have hopen : IsOpen {x : Space | (t, x) ∈ interior U} :=
    isOpen_interior.preimage (continuous_const.prodMk continuous_id)
  refine (setLIntegral_mono' hopen.measurableSet fun x hx ↦ le_of_eq ?_).trans
    (lintegral_mono_set fun x hx ↦ interior_subset (s := U) hx)
  rw [ResidualRegularity.residual_congr (z := (t, x)) (hu (t, x) (interior_subset hx) ht.2)
    (EventuallyEq.refl _ p)]

/-- **The critical line.** Viscosity one. Let `U` be a neighbourhood of the singular point, let
the velocity `u` agree with `u_B = selectedBaseVelocity B` near every point of `U` with `t < 1`,
and let the space slices of the pressure `p` be `C¹` at these points. For real
`a > 0` and `b ≥ 1` on the line `2 / a + 3 / b = 3`, on which the norm of a force in `L^a` in time
with values in `L^b` in space is invariant under the scaling of the equations, the lower integral
over `(T₀, 1)` of the `a`-th power of `(∫ ‖R‖ ^ b) ^ (1 / b)` is infinite, for every `T₀ < 1`: on
this line `a ((3/2 + h) - (3/2 - h) / b) = 1 + 2 h (a + b / 3) / b`. So no pressure with `C¹`
space slices gives a field that is the base velocity near the singular point a force for which
this quantity is finite, for any such pair on the critical line.
Why it matters: on the critical line the size of a force does not change under the scaling of
the equations, and the divergence holds on the whole line.
Proof idea: `selected_lintegral_rpow_residual_eq_top`; on the line its condition on the
exponents holds because `h > 0`. -/
@[answers truncation : family]
theorem selected_lintegral_rpow_residual_critical_eq_top (B : ℕ)
    (hU : U ∈ 𝓝 ((1 : ℝ), (0 : Space)))
    (hu : ∀ z ∈ U, z.1 < 1 → u =ᶠ[𝓝 z] selectedBaseVelocity B)
    (hp : ∀ z ∈ U, z.1 < 1 → ContDiffAt ℝ 1 (fun y : Space ↦ p (z.1, y)) z.2) {a b : ℝ}
    (ha : 0 < a) (hb : 1 ≤ b) (hline : 2 / a + 3 / b = 3) {T₀ : ℝ} (hT₀ : T₀ < 1) :
    ∫⁻ t in Ioo T₀ 1, ((∫⁻ x in {x : Space | (t, x) ∈ U},
      ‖navierStokesResidual u p t x‖ₑ ^ b) ^ (1 / b)) ^ a = ∞ := by
  refine selected_lintegral_rpow_residual_eq_top B hU hu hp ha hb ?_ hT₀
  have hh : 0 < SelectedPrimary.h := SelectedPrimary.outgoing.data.h_pos
  have hbpos : 0 < b := zero_lt_one.trans_le hb
  have hab : 3 * (a * b) = 2 * b + 3 * a := by
    field_simp at hline
    linarith
  have key : a * (3 / 2 + SelectedPrimary.h - (3 / 2 - SelectedPrimary.h) / b) - 1 =
      (a * (b * (3 / 2 + SelectedPrimary.h) - (3 / 2 - SelectedPrimary.h)) - b) / b := by
    field_simp
  have hnum : 0 ≤ a * (b * (3 / 2 + SelectedPrimary.h) - (3 / 2 - SelectedPrimary.h)) - b := by
    have h3 : a * b * (3 / 2 + SelectedPrimary.h) =
        (2 * b + 3 * a) * (3 / 2 + SelectedPrimary.h) / 3 := by
      rw [show a * b = (2 * b + 3 * a) / 3 by linarith]
      ring
    nlinarith [h3, mul_pos ha hh, mul_pos hbpos hh]
  have := div_nonneg hnum hbpos.le
  linarith

/-- **The whole correction removed below a similarity scale: divergent moments of the force.**
Let `u` be any velocity field (for example the velocity of a flow of Theorem 1.1), let `c` be a
function of the similarity scale that vanishes for `q ≤ Q₀`, `Q₀ > 0`, let `U` be a neighbourhood
of the singular point and let `p` be a pressure whose space slices are `C¹` at the points of `U`
with `t < 1`. Then for every `a ≥ (5/2 - h) / (3/2 + h)` and every `T₀ < 1` the integral of the
`a`-th power of the Navier–Stokes residual of `(u_B + c (q) (u - u_B), p)` over the points of
`U` with `T₀ < t < 1`, first over the slice at the time `t` and then over `t`, is infinite.
Viscosity one.
Why it matters: the moments of the force diverge for a flow whose correction is removed below
a similarity scale, for every pressure with `C¹` space slices.
Proof idea: `selected_lintegral_residual_eq_top` on the part of `U` where the similarity scale
is below `Q₀` (`exists_nhds_scale_lt`); there the cut field is the base velocity. -/
@[answers truncation : family]
theorem selected_scaleCut_lintegral_eq_top (B : ℕ) (u : VelocityField) {Q₀ : ℝ} (hQ : 0 < Q₀)
    (h0 : ∀ q : ℝ, q ≤ Q₀ → c q = 0) (hU : U ∈ 𝓝 ((1 : ℝ), (0 : Space)))
    (hp : ∀ z ∈ U, z.1 < 1 → ContDiffAt ℝ 1 (fun y : Space ↦ p (z.1, y)) z.2) {a : ℝ}
    (ha : (5 / 2 - SelectedPrimary.h) / (3 / 2 + SelectedPrimary.h) ≤ a) {T₀ : ℝ}
    (hT₀ : T₀ < 1) :
    ∫⁻ t in Ioo T₀ 1, ∫⁻ x in {x : Space | (t, x) ∈ U},
      ‖navierStokesResidual (scaleCut SelectedPrimary.h c u (selectedBaseVelocity B)) p t x‖ₑ ^ a =
        ∞ := by
  have hh := SelectedPrimary.outgoing.data.h_pos
  have hh1 := SelectedPrimary.outgoing.data.h_lt_half
  obtain ⟨V, hV, hsub⟩ := exists_nhds_scale_lt hh hh1 hQ
  have h := selected_lintegral_residual_eq_top B (U := U ∩ V) (inter_mem hU hV)
    (fun z hz ht ↦ scaleCut_eventuallyEq hh hh1 h0 u (selectedBaseVelocity B) ht (hsub z hz.2 ht))
    (fun z hz ht ↦ hp z hz.1 ht) ha hT₀
  exact top_le_iff.1 (h.ge.trans (lintegral_mono fun t ↦ lintegral_mono_set fun x hx ↦ hx.1))

/-- **The corrections cut in time: divergent moments of the force.** Let `u` be any velocity
field, let `c` be a function of time that vanishes from a time `T₂ < 1` on, let `U` be a
neighbourhood of the singular point and let `p` be a pressure whose space slices are `C¹` at the
points of `U` with `t < 1`. Then for every `a ≥ (5/2 - h) / (3/2 + h)` and every `T₀ < 1` the
integral of the `a`-th power of the Navier–Stokes residual of `(u_B + c (u - u_B), p)` over the
points of `U` with `T₀ < t < 1`, first over the slice at the time `t` and then over `t`, is
infinite. Viscosity one. Why it matters: the moments of the force diverge also for the cut in
time. Proof idea: `selected_lintegral_residual_eq_top` on the part of `U` after `T₂`, where the
cut field is the base velocity. -/
theorem selected_cutField_lintegral_eq_top (B : ℕ) (u : VelocityField) {T₂ : ℝ} (hT₂ : T₂ < 1)
    (h0 : ∀ t : ℝ, T₂ ≤ t → c t = 0) (hU : U ∈ 𝓝 ((1 : ℝ), (0 : Space)))
    (hp : ∀ z ∈ U, z.1 < 1 → ContDiffAt ℝ 1 (fun y : Space ↦ p (z.1, y)) z.2) {a : ℝ}
    (ha : (5 / 2 - SelectedPrimary.h) / (3 / 2 + SelectedPrimary.h) ≤ a) {T₀ : ℝ}
    (hT₀ : T₀ < 1) :
    ∫⁻ t in Ioo T₀ 1, ∫⁻ x in {x : Space | (t, x) ∈ U},
      ‖navierStokesResidual (cutField c u (selectedBaseVelocity B)) p t x‖ₑ ^ a = ∞ := by
  have h := selected_lintegral_residual_eq_top B (U := U ∩ {z : SpaceTime | T₂ < z.1})
    (inter_mem hU (after_mem_nhds hT₂))
    (fun z hz _ ↦ cutField_eventuallyEq h0 u (selectedBaseVelocity B) hz.2)
    (fun z hz ht ↦ hp z hz.1 ht) ha hT₀
  exact top_le_iff.1 (h.ge.trans (lintegral_mono fun t ↦ lintegral_mono_set fun x hx ↦ hx.1))

end Lebesgue

end NavierStokes.Experiments.BandCut
