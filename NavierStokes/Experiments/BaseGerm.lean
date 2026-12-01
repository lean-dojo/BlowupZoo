/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
import NavierStokes.ForceCurl.Viscosity
import NavierStokes.Robustness.ResidualLine
import Questions.NavierStokes

/-!
# Fields that are the base velocity near the singular point: unbounded residual for every pressure

## Motivation

Question `truncation` (Hou's fourth question), thought experiment `truncate` (keep `N` pulse
bands): if the waves and the corrections of the flow of Theorem 1.1 are kept in the pulse bands
above a scale and removed below it, what force does the field that is left need? At viscosity
one and near the singular point `(1, 0)` the flow of Theorem 1.1 is the base flow `(u_B, p_B)`
of Proposition 5.5 of the paper plus the waves and the corrections of Sections 7 to 9. The
theorems of this module assume that a velocity field agrees with the base velocity `u_B` near
the singular point before time one. They say what force such a field needs, for every pressure.
That a truncated field satisfies the assumption is not proved here.
`NavierStokes.Experiments.BandCut` proves it for two cuts of the whole difference `u - u_B`.

## The idea

The residual of the equations at a point depends only on the velocity and the pressure near
the point. So a field that is the base velocity near the singular point has there the residual
of the base velocity with the pressure at hand, and the bounds of `NavierStokes.BaseForce` for
the base velocity hold for it. For the base flow with its own pressure the residual has the
size `q ^ (-(3/2 + h))` on small circles about the axis, where `q` is the similarity scale,
which tends to zero at the singular point. Another pressure changes the residual by a
gradient. On such a circle the angular component of a gradient is the derivative of a function
along the circle, so it vanishes at some angle, and there the angular component of the
residual is that of the base flow. So for every pressure the residual is unbounded near the
singular point. A function that is continuous at the singular point is bounded near it, so no
such function is the force, and the field is not the velocity of a flow of Theorem 1.1. At a
viscosity `ν > 0` the same holds for the rescaled base velocity: the fields rescaled back to
viscosity one agree with the base velocity, and the residual at viscosity `ν` is `√ν` times
the residual at viscosity one of the fields rescaled back, at the rescaled point.

## Main results

The hypothesis. The statements are about every velocity field `u` that agrees with the base
velocity near the points before the singular time in a neighbourhood of the singular point:
there is a neighbourhood `U` of `(1, 0)` in space-time such that `u = u_B` on a neighbourhood of
every point `z` of `U` with `t < 1` (in Lean: `∀ z ∈ U, z.1 < 1 → u =ᶠ[𝓝 z] u_B`). Nothing else
is assumed about `u`. It need not be smooth or divergence free, and it is arbitrary away from
the singular point and from time one on. The statements on circles (`exists_residual_ge`,
`exists_residual_bounds`) ask for the agreement only near the points of one circle, or near one
point. The pressure `p` is arbitrary, except that its space slices `y ↦ p (t, y)` are
differentiable at the points concerned. Nothing is assumed about its dependence on time. The
statements `exists_residual_bounds`, `exists_residual_bounds_at_viscosity` and
`selected_exists_residual_bounds` ask instead that it agrees with the base pressure `p_B` near
the point (at a viscosity `ν`: with the rescaled base pressure `ν p_B (t, x / √ν)`). The four
statements with `not_candidate` in their names ask nothing of the pressure.

Conventions. Unless a viscosity `ν` is named, the residual is
`NavierStokes.ProblemStatement.navierStokesResidual`, that is `∂ₜu + (u · ∇) u - Δu + ∇p`, at
viscosity one, the normalization of the base flow. The base flow is
`AnnularSlowBase.velocity H v upper B`, `AnnularSlowBase.pressure H v upper B` for a cone
certificate `H`, a finite modulation `v` with a full true cone (`hcone`), every `upper` and
every `B`, as in `NavierStokes.BaseForce`; `h` is the exponent `F.data.h` of the profile,
`0 < h < 1/2`. The theorems named `selected_…` are the case of the profile `SelectedPrimary` of
the construction of Theorem 1.1, with `upper = SelectedPrimary.upper`, every `B` (the
construction uses `B = SelectedCandidateConstruction.selectedBudget`) and
`h = SelectedPrimary.h`; there `u_B = selectedBaseVelocity B` and `p_B = selectedBasePressure B`.
At a viscosity `ν > 0` the base velocity is replaced by its rescaling `√ν u_B (t, x / √ν)`
(`ViscosityScaling.scaledVelocity ν u_B`, the rescaling (10.22) of the paper), and the residual
is the one at viscosity `ν` (`NavierStokesR3.ProblemStatement.navierStokesResidual ν`).

Every pressure, viscosity one:

* **family** `NavierStokes.Experiments.BandCut.exists_residual_ge`: there are a radius `X` of
  the active annulus, `c > 0` and `q₀ > 0` such that for every velocity `u`, every pressure `p`
  and every `0 < q ≤ q₀`: if `u` agrees with `u_B` near every point of the circle `t = 1 - q`,
  `r = √(2 q X)`, `z = 0` (the points `BaseForce.planePoint X θ q`) and the space slice of `p`
  is differentiable at these points, then at some point of the circle the angular component of
  the residual of `(u, p)` is at least `c q ^ (-(3/2 + h))` in absolute value. The constants do
  not depend on `u` or `p`.
* **family** `NavierStokes.Experiments.BandCut.exists_residual_ge_of_nhds`: the bound on all
  small circles in a neighbourhood. There are a radius `X` of the active annulus and `c > 0`
  such that every neighbourhood `U` of `(1, 0)` has a `q₁ > 0` with: under the hypothesis on
  `U`, for every pressure `p` whose space slices are differentiable at the points of `U` with
  `t < 1`, and for every `0 < q ≤ q₁`, there is an angle `θ` such that `planePoint X θ q` lies
  in `U` and the angular component of the residual of `(u, p)` at this point is at least
  `c q ^ (-(3/2 + h))` in absolute value. There `t = 1 - q`, so the bound is
  `c (1 - t) ^ (-(3/2 + h))`. `X` and `c` do not depend on `U`, `u`, `p`, and `q₁` depends on
  `U` only.
* **family** `NavierStokes.Experiments.BandCut.residual_unbounded`: under the hypothesis on
  `U`, the residual of `(u, p)` exceeds every bound at a point of `U` with `t < 1`. So does
  every function that equals the residual at the points of `U` with `t < 1`.
* **family** `NavierStokes.Experiments.BandCut.force_not_continuousAt`: under the hypothesis on
  `U`, no function that equals the residual of `(u, p)` at the points of `U` with `t < 1` is
  continuous at the singular point. So no force that is continuous at the singular point, in
  particular no smooth force, has `(u, p)` as a solution before the singular time near that
  point, for any pressure with differentiable space slices.
* **family** `NavierStokes.Experiments.BandCut.not_candidate`: under the hypothesis on `U`, the
  field `u` is not the velocity of a flow with the properties of Theorem 1.1 at viscosity one
  (`NavierStokesR3.ProblemStatement.CandidateProperties 1 u p f K`), for any pressure, force and
  compact set.
* **family** `NavierStokes.Experiments.BandCut.exists_residual_bounds`: the base pressure. There
  are a radius `X` of the active annulus, `c > 0`, `C` and `q₀ > 0` such that for every
  `(u, p)`, every `0 < q ≤ q₀` and every angle `θ`: if `u` agrees with `u_B` and `p` with `p_B`
  near the point `planePoint X θ q`, then the residual of `(u, p)` at this point has norm
  between `c q ^ (-(3/2 + h))` and `C q ^ (-(3/2 + h))`.

Every viscosity `ν > 0`, the base flow rescaled by (10.22):

* **family** `NavierStokes.Experiments.BandCut.exists_residual_ge_at_viscosity`,
  `exists_residual_bounds_at_viscosity`: the two statements on circles, on the circles
  `t = 1 - q`, `r = √ν √(2 q X)`, `z = 0`. The bounds are `√ν` times those at viscosity one,
  with the same `X`, `c`, `C`, `q₀` for all `ν`.
* **family** `NavierStokes.Experiments.BandCut.force_not_continuousAt_at_viscosity`,
  `NavierStokes.Experiments.BandCut.not_candidate_at_viscosity`, with
  `residual_unbounded_at_viscosity`: the absence of a force that is continuous at the singular
  point, the statement about the properties of Theorem 1.1 at viscosity `ν`, and the unbounded
  residual, for every velocity field that agrees with the rescaled base velocity near the
  points before the singular time in a neighbourhood of the singular point.
  `force_not_continuousAt` and `not_candidate` are the case `ν = 1`.

The profile of the construction:

* **family** `NavierStokes.Experiments.BandCut.selected_force_not_continuousAt`,
  `selected_not_candidate`, `selected_residual_unbounded`, `selected_exists_residual_ge`,
  `selected_exists_residual_ge_of_nhds`, `selected_exists_residual_bounds`,
  `selected_force_not_continuousAt_at_viscosity`, `selected_not_candidate_at_viscosity`: the
  statements above for the base flow of the profile `SelectedPrimary` of the construction of
  Theorem 1.1, that is for `u_B = selectedBaseVelocity B` and `p_B = selectedBasePressure B`
  with every budget `B`. `NavierStokes.Experiments.BandCut` applies six of them to its cut
  fields.

## Relations

Earlier results used: `NavierStokes.BaseForce.exists_residual_ge_of_pressure`,
`NavierStokes.BaseForce.exists_planePoint_residual_bounds` and
`NavierStokes.BaseForce.residual_unbounded_of_pressure` (the bounds for the base velocity
itself), `NavierStokes.ResidualRegularity.residual_congr` (the residual at a point depends only
on the fields near the point), `NavierStokesR3.ViscosityScaling.rescale_residual` (the
rescaling (10.22)) and `NavierStokesR3.ResidualLine.candidate_regular` (the pressure of a flow
with the properties of Theorem 1.1 has differentiable space slices for `0 < t < 1`).

Generalized: the three statements of `NavierStokes.BaseForce` are the case `u = u_B` of
`exists_residual_ge` and of `residual_unbounded`, and the case `u = u_B`, `p = p_B` of
`exists_residual_bounds`.

Corollaries inside the module. `exists_residual_ge_of_nhds` is `exists_residual_ge` on all
small circles in a neighbourhood of the singular point. The statements `…_at_viscosity` on
circles and on the unbounded residual are the statements at viscosity one for the rescaled
fields; `force_not_continuousAt_at_viscosity` follows from `residual_unbounded_at_viscosity`,
and `not_candidate_at_viscosity` from it. `selected_exists_residual_ge`,
`selected_exists_residual_ge_of_nhds`, `selected_exists_residual_bounds`,
`selected_residual_unbounded`, `selected_force_not_continuousAt`, `selected_not_candidate`,
`selected_force_not_continuousAt_at_viscosity` and `selected_not_candidate_at_viscosity` are
the theorems without the prefix for the profile of the construction.

Used later: `NavierStokes.Experiments.BandCut` imports this module and applies six of its
theorems to the cut fields `cutField` and `scaleCut`. Its `selected_cutField_exists_residual_ge`
uses `selected_exists_residual_ge` of this module, its `selected_cutField_residual_bounds` uses
`selected_exists_residual_bounds`, its `selected_cutField_residual_unbounded` uses
`selected_residual_unbounded`, its `selected_cutField_force_not_continuousAt` and
`selected_scaleCut_force_not_continuousAt` use `selected_force_not_continuousAt`, its
`selected_cutField_force_not_continuousAt_at_viscosity` uses
`selected_force_not_continuousAt_at_viscosity`, and its `selected_scaleCut_not_candidate` uses
`selected_not_candidate`. No other module of the library imports this one.

## What stays open

* This module gives no field that satisfies the hypothesis, other than the base velocity
  itself. That a way of keeping `N` bands gives a field that agrees with the base velocity near
  the points before the singular time close to the singular point is the hypothesis of the
  statements. `NavierStokes.Experiments.BandCut` proves it for two cuts of the whole difference
  `u - u_B`, not for a truncation that keeps finitely many pulse bands.
* Nothing is said about a velocity field that keeps `N` bands and does not agree with the base
  velocity there. Such a field is not covered, and it could have a smooth force for another
  reason.
* For a general pressure the lower bound is at one point of each circle, and the point depends
  on the pressure. No bound at every angle and no upper bound is proved for a general pressure.
  The two-sided bound needs the base pressure near the point. The radius of the two-sided bound
  need not be the radius of the bound for every pressure.
* The base flow is at viscosity one, the normalization of `NavierStokes.BaseForce`. The
  statements at a viscosity `ν > 0` are about the base flow rescaled by (10.22). They are the
  statements at viscosity one transported by this rescaling and say nothing about another flow.
  `exists_residual_ge_of_nhds` is at viscosity one only.
* The space slices of the pressure must be differentiable at the points concerned. The proofs
  use the gradient of the pressure there; Lean's `fderiv` is defined without this hypothesis,
  but then it is zero and is not a gradient.
* The radius `X` and the constants `c`, `C`, `q₀`, `q₁` are not computed. They come from the
  existence statements of `NavierStokes.BaseForce`.
* The moments of the residual and the speed at the origin are not treated here. They are in
  `NavierStokes.Experiments.BandCut`.

## Implementation notes

The declarations of this module are in the namespace `NavierStokes.Experiments.BandCut`, as
are those of the module `NavierStokes.Experiments.BandCut`, which imports this one. The module
is named after its hypothesis: the field `u` has the germ of the base velocity at every point
before the singular time in a neighbourhood of the singular point.

That the residual at a point depends only on the germs of the velocity and the pressure is
already in the library: `NavierStokes.ResidualRegularity.residual_congr` at viscosity one and
`NavierStokes.PeriodicLocalization.residual_viscosity_congr` at every viscosity. No regularity
is needed, because every term of the residual is a derivative in the totalized sense of
`fderiv`. This file adds no copy of these lemmas. `residual_unbounded` is
`NavierStokes.BaseForce.residual_unbounded_of_pressure` with this congruence. The statements at
a viscosity `ν` apply `NavierStokesR3.ViscosityScaling.rescale_residual` to the fields rescaled
back to viscosity one. `exists_residual_ge_of_nhds` uses the lemma `eventually_planePoint_mem`
of `NavierStokes.Robustness.BaseForce` (for small `q` the whole circle lies in a given
neighbourhood of the singular point).

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Theorem 1.1; Section 2: the residual of the background alone becomes unbounded as `t ↑ 1`;
  Section 3.3: the scale `q^(-3/2-h)`; Proposition 5.5: the base flow; Sections 7 to 9: the waves
  and the corrections; Section 10.4: the rescaling (10.22).
-/

open Set Filter
open scoped Topology

namespace NavierStokes.Experiments.BandCut

open ProblemStatement CorrectionInitialization
open BaseForce (planePoint angularComponent)
open NavierStokesR3.ResidualLine (selectedBaseVelocity selectedBasePressure)
open NavierStokesR3.ViscosityScaling (rescale scaledVelocity scaledPressure)

open NavierStokes.BaseForce (eventually_planePoint_mem)

/-! ### Fields that agree with the base velocity, at viscosity one -/

section Base

variable {F : OutgoingProfile.Profile} {W : NominalProfile.Witness F}
  (H : NominalConeAssembly.Certificate W) {ld : ModulatedProfileAssembly.LoopData W}
  (v : ModulatedProfileAssembly.Witness ld)

/-- **Every field that agrees with the base velocity near a circle, every pressure.** On a full
true cone there are a radius `X` in the active annulus, `c > 0` and `q₀ > 0` such that for every
velocity field `u`, every pressure `p` and every `0 < q ≤ q₀`: if `u` agrees with the base
velocity `u_B` on a neighbourhood of every point `planePoint X θ q` of the circle `t = 1 - q`,
`r = √(2 q X)`, `z = 0`, and `p` is differentiable in space at every point of the circle, then
there is an angle `θ` such that the angular component of the Navier–Stokes residual of `(u, p)`
at `planePoint X θ q` is at least `c q ^ (-(3/2 + h))` in absolute value. The norm of that
residual is then at least as large (`BaseForce.abs_angularComponent_le`). The radius and the
constants are those of `BaseForce.exists_residual_ge_of_pressure`; they do not depend on `u` or
`p` and are not computed. The angle depends on the pressure. Viscosity one.
Why it matters: the lower bound for the force of the base velocity holds for every field that
is the base velocity near one small circle, whatever the pressure.
Proof idea: the residual at a point depends only on the fields near the point
(`ResidualRegularity.residual_congr`), so this is `BaseForce.exists_residual_ge_of_pressure`. -/
@[answers truncation : family]
theorem exists_residual_ge (hcone : LeadingStressWeights.FullTrueCone v) (upper : ℝ) (B : ℕ) :
    ∃ X ∈ Ioo (NominalConeAssembly.activeLeft W) (NominalConeAssembly.activeRight W),
      ∃ c : ℝ, 0 < c ∧ ∃ q₀ : ℝ, 0 < q₀ ∧
        ∀ (u : VelocityField) (p : PressureField) (q : ℝ), 0 < q → q ≤ q₀ →
          (∀ θ : ℝ, u =ᶠ[𝓝 (planePoint X θ q)] AnnularSlowBase.velocity H v upper B) →
          (∀ θ : ℝ, DifferentiableAt ℝ (fun y : Space ↦ p (1 - q, y)) (planePoint X θ q).2) →
          ∃ θ : ℝ, c * q ^ (-(3 / 2 + F.data.h)) ≤
            |angularComponent θ (navierStokesResidual u p (planePoint X θ q).1
              (planePoint X θ q).2)| := by
  obtain ⟨X, hX, c, hc, q₀, hq₀, hb⟩ :=
    BaseForce.exists_residual_ge_of_pressure H v hcone upper B
  refine ⟨X, hX, c, hc, q₀, hq₀, fun u p q hq hq' hu hp ↦ ?_⟩
  obtain ⟨θ, hθ⟩ := hb p q hq hq' hp
  exact ⟨θ, by rwa [ResidualRegularity.residual_congr (hu θ) (EventuallyEq.refl _ p)]⟩

/-- **The bound on all small circles in a neighbourhood of the singular point.** On a full true
cone there are a radius `X` in the active annulus and `c > 0` such that for every neighbourhood
`U` of the singular point `(1, 0)` there is `q₁ > 0` with the following property. Let `u` be a
velocity field that agrees with the base velocity `u_B` on a neighbourhood of every point of `U`
with `t < 1`, and let `p` be a pressure that is differentiable in space at these points. Then
for every `0 < q ≤ q₁` there is an angle `θ` such that `planePoint X θ q` lies in `U` and the
angular component of the Navier–Stokes residual of `(u, p)` at this point is at least
`c q ^ (-(3/2 + h))` in absolute value. At this point `t = 1 - q`, so the bound is
`c (1 - t) ^ (-(3/2 + h))`. The radius and `c` do not depend on `U`, `u`, `p`; `q₁` depends on
`U` only. Viscosity one. -/
theorem exists_residual_ge_of_nhds (hcone : LeadingStressWeights.FullTrueCone v) (upper : ℝ)
    (B : ℕ) :
    ∃ X ∈ Ioo (NominalConeAssembly.activeLeft W) (NominalConeAssembly.activeRight W),
      ∃ c : ℝ, 0 < c ∧ ∀ U ∈ 𝓝 ((1 : ℝ), (0 : Space)), ∃ q₁ : ℝ, 0 < q₁ ∧
        ∀ (u : VelocityField) (p : PressureField),
          (∀ z ∈ U, z.1 < 1 → u =ᶠ[𝓝 z] AnnularSlowBase.velocity H v upper B) →
          (∀ z ∈ U, z.1 < 1 → DifferentiableAt ℝ (fun y : Space ↦ p (z.1, y)) z.2) →
          ∀ q : ℝ, 0 < q → q ≤ q₁ → ∃ θ : ℝ, planePoint X θ q ∈ U ∧
            c * q ^ (-(3 / 2 + F.data.h)) ≤
              |angularComponent θ (navierStokesResidual u p (planePoint X θ q).1
                (planePoint X θ q).2)| := by
  obtain ⟨X, hX, c, hc, q₀, hq₀, hb⟩ := exists_residual_ge H v hcone upper B
  refine ⟨X, hX, c, hc, fun U hU ↦ ?_⟩
  obtain ⟨q₁, hq₁, hsub⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1
    ((eventually_planePoint_mem X hU).and (Ioc_mem_nhdsGT hq₀))
  refine ⟨q₁, hq₁, fun u p hu hp q hq hq' ↦ ?_⟩
  obtain ⟨hqU, hq0⟩ := hsub ⟨hq, hq'⟩
  obtain ⟨θ, hθ⟩ := hb u p q hq hq0.2
    (fun θ ↦ hu (planePoint X θ q) (hqU θ) (sub_lt_self 1 hq))
    (fun θ ↦ hp (planePoint X θ q) (hqU θ) (sub_lt_self 1 hq))
  exact ⟨θ, hqU θ, hθ⟩

/-- **Every flow that agrees with the base flow near a point of a circle.** On a full true cone
there are a radius `X` in the active annulus, `c > 0`, `C` and `q₀ > 0` such that for every
velocity field `u`, every pressure `p`, every `0 < q ≤ q₀` and every angle `θ`: if `u` agrees
with the base velocity `u_B` and `p` agrees with the base pressure `p_B` on a neighbourhood of
the point `planePoint X θ q`, then the norm of the Navier–Stokes residual of `(u, p)` at this
point lies between `c q ^ (-(3/2 + h))` and `C q ^ (-(3/2 + h))`. The radius and the constants
are those of `BaseForce.exists_planePoint_residual_bounds`; the radius need not be that of
`exists_residual_ge`. They do not depend on `u` or `p` and are not computed. Viscosity one.
Why it matters: with the base pressure the size of the residual is known from both sides and at
every angle, so the rate `q ^ (-(3/2 + h))` is exact up to constants. -/
theorem exists_residual_bounds (hcone : LeadingStressWeights.FullTrueCone v) (upper : ℝ)
    (B : ℕ) :
    ∃ X ∈ Ioo (NominalConeAssembly.activeLeft W) (NominalConeAssembly.activeRight W),
      ∃ c C : ℝ, 0 < c ∧ ∃ q₀ : ℝ, 0 < q₀ ∧
        ∀ (u : VelocityField) (p : PressureField) (q : ℝ), 0 < q → q ≤ q₀ → ∀ θ : ℝ,
          u =ᶠ[𝓝 (planePoint X θ q)] AnnularSlowBase.velocity H v upper B →
          p =ᶠ[𝓝 (planePoint X θ q)] AnnularSlowBase.pressure H v upper B →
          c * q ^ (-(3 / 2 + F.data.h)) ≤
              ‖navierStokesResidual u p (planePoint X θ q).1 (planePoint X θ q).2‖ ∧
            ‖navierStokesResidual u p (planePoint X θ q).1 (planePoint X θ q).2‖ ≤
              C * q ^ (-(3 / 2 + F.data.h)) := by
  obtain ⟨X, hX, c, C, hc, q₀, hq₀, hb⟩ :=
    BaseForce.exists_planePoint_residual_bounds H v hcone upper B
  refine ⟨X, hX, c, C, hc, q₀, hq₀, fun u p q hq hq' θ hu hp ↦ ?_⟩
  rw [ResidualRegularity.residual_congr hu hp]
  exact hb q hq hq' θ

variable {u : VelocityField} {p : PressureField} {U : Set SpaceTime}

/-- **The residual is not bounded near the singular point.** On a full true cone, let `u` be a
velocity field that agrees with the base velocity `u_B` on a neighbourhood of every point with
`t < 1` of a neighbourhood `U` of the singular point `(1, 0)`, and let `p` be a pressure that is
differentiable in space at these points. Then for every bound `M` there is a point of `U` with
`t < 1` where the Navier–Stokes residual of `(u, p)` exceeds `M`. Viscosity one.
Why it matters: it excludes every force that is bounded near the singular point. Proof idea:
`BaseForce.residual_unbounded_of_pressure`; the residual depends only on the fields near a point. -/
theorem residual_unbounded (hcone : LeadingStressWeights.FullTrueCone v) (upper : ℝ) (B : ℕ)
    (hU : U ∈ 𝓝 ((1 : ℝ), (0 : Space)))
    (hu : ∀ z ∈ U, z.1 < 1 → u =ᶠ[𝓝 z] AnnularSlowBase.velocity H v upper B)
    (hp : ∀ z ∈ U, z.1 < 1 → DifferentiableAt ℝ (fun y : Space ↦ p (z.1, y)) z.2) (M : ℝ) :
    ∃ z ∈ U, z.1 < 1 ∧ M < ‖navierStokesResidual u p z.1 z.2‖ := by
  obtain ⟨z, hz, ht, hM⟩ := BaseForce.residual_unbounded_of_pressure H v hcone upper B p hU hp M
  exact ⟨z, hz, ht,
    by rwa [ResidualRegularity.residual_congr (hu z hz ht) (EventuallyEq.refl _ p)]⟩

end Base

/-! ### Every viscosity -/

section Viscosity

/-- If `g` agrees with `b • w (t, a⁻¹ x)` near the point `(t, a x)`, then `b⁻¹ • g (t, a x)`
agrees with `w` near the point `(t, x)`, for `a ≠ 0` and `b ≠ 0`. -/
private theorem rescale_inv_eventuallyEq {V : Type*} [AddCommGroup V] [Module ℝ V] {a b : ℝ}
    (ha : a ≠ 0) (hb : b ≠ 0) {g w : SpaceTime → V} {t : ℝ} {x : Space}
    (h : g =ᶠ[𝓝 ((t, a • x) : SpaceTime)] rescale b a⁻¹ w) :
    rescale b⁻¹ a g =ᶠ[𝓝 ((t, x) : SpaceTime)] w := by
  have hc : Continuous fun y : SpaceTime ↦ ((y.1, a • y.2) : SpaceTime) :=
    continuous_fst.prodMk (continuous_snd.const_smul a)
  filter_upwards [h.comp_tendsto (hc.tendsto (t, x))] with y hy
  have hy' : g (y.1, a • y.2) = b • w (y.1, a⁻¹ • a • y.2) := hy
  change b⁻¹ • g (y.1, a • y.2) = w y
  rw [hy', inv_smul_smul₀ hb, inv_smul_smul₀ ha]

/-- If the space slice of `p` at time `t` is differentiable at `a x`, then the space slice of
`b • p (t, a x)` at time `t` is differentiable at `x`. -/
private theorem rescale_slice_differentiableAt (a b : ℝ) {p : PressureField} {t : ℝ} {x : Space}
    (h : DifferentiableAt ℝ (fun y : Space ↦ p (t, y)) (a • x)) :
    DifferentiableAt ℝ (fun y : Space ↦ rescale b a p (t, y)) x := by
  have h1 : DifferentiableAt ℝ (fun y : Space ↦ a • y) x := differentiableAt_id.const_smul a
  exact (h.comp x h1).const_smul b

/-- The residual of `(u, p)` at viscosity `a² μ` at the point `(t, a x)` is `a` times the
residual at viscosity `μ`, at `(t, x)`, of the fields `a⁻¹ u (t, a x)` and `a⁻² p (t, a x)`. This
is `ViscosityScaling.rescale_residual` for the fields rescaled back. -/
private theorem residual_rescale_inv (μ : ℝ) {a : ℝ} (ha : a ≠ 0) (u : VelocityField)
    (p : PressureField) (t : ℝ) (x : Space) :
    NavierStokesR3.ProblemStatement.navierStokesResidual (a ^ 2 * μ) u p t (a • x) =
      a • NavierStokesR3.ProblemStatement.navierStokesResidual μ (rescale a⁻¹ a u)
        (rescale (a ^ 2)⁻¹ a p) t x := by
  have hu : rescale a a⁻¹ (rescale a⁻¹ a u) = u := by
    funext z
    change a • a⁻¹ • u (z.1, a • a⁻¹ • z.2) = u z
    rw [smul_inv_smul₀ ha, smul_inv_smul₀ ha]
  have hp : rescale (a ^ 2) a⁻¹ (rescale (a ^ 2)⁻¹ a p) = p := by
    funext z
    change a ^ 2 • (a ^ 2)⁻¹ • p (z.1, a • a⁻¹ • z.2) = p z
    rw [smul_inv_smul₀ (pow_ne_zero 2 ha), smul_inv_smul₀ ha]
  have h := NavierStokesR3.ViscosityScaling.rescale_residual μ a ha (rescale a⁻¹ a u)
    (rescale (a ^ 2)⁻¹ a p) t (a • x)
  rwa [hu, hp, inv_smul_smul₀ ha] at h

/-- The angular component is homogeneous. -/
private theorem angularComponent_smul (θ a : ℝ) (V : Space) :
    angularComponent θ (a • V) = a * angularComponent θ V := by
  simp only [angularComponent, PiLp.smul_apply, smul_eq_mul]
  ring

/-- A function that exceeds every bound in every neighbourhood of a point is not continuous at
the point. -/
private theorem not_continuousAt_of_unbounded {f : SpaceTime → Space} {z₀ : SpaceTime}
    (h : ∀ V ∈ 𝓝 z₀, ∀ M : ℝ, ∃ z ∈ V, M < ‖f z‖) : ¬ ContinuousAt f z₀ := by
  intro hc
  have hV : {z : SpaceTime | ‖f z‖ < ‖f z₀‖ + 1} ∈ 𝓝 z₀ :=
    hc.norm.tendsto.eventually (gt_mem_nhds (lt_add_one _))
  obtain ⟨z, hz, hM⟩ := h _ hV (‖f z₀‖ + 1)
  exact lt_asymm hM hz

variable {F : OutgoingProfile.Profile} {W : NominalProfile.Witness F}
  (H : NominalConeAssembly.Certificate W) {ld : ModulatedProfileAssembly.LoopData W}
  (v : ModulatedProfileAssembly.Witness ld)

/-- **Every viscosity: every field that agrees with the rescaled base velocity near a circle,
every pressure.** On a full true cone there are a radius `X` in the active annulus, `c > 0` and
`q₀ > 0`, those of `exists_residual_ge`, such that for every viscosity `ν > 0`, every velocity
field `u`, every pressure `p` and every `0 < q ≤ q₀`: if `u` agrees with the rescaled base
velocity `√ν u_B (t, x / √ν)` on a neighbourhood of every point of the circle `t = 1 - q`,
`r = √ν √(2 q X)`, `z = 0`, and `p` is differentiable in space at every point of this circle,
then there is an angle `θ` such that the angular component of the Navier–Stokes residual of
`(u, p)` at viscosity `ν`, at the point of the circle with the angle `θ`, is at least
`c √ν q ^ (-(3/2 + h))` in absolute value. The rescaled velocity is `scaledVelocity ν u_B`, the
rescaling (10.22) of the paper, and the points of the circle are
`(1 - q, √ν • (planePoint X θ q).2)`. The radius and the constants do not depend on `ν`, `u`,
`p`. For `ν = 1` this is `exists_residual_ge`.
Why it matters: the constants do not depend on the viscosity; only the factor `√ν` enters.
Proof idea: the fields rescaled back to viscosity one agree with the base velocity, and the
residual scales by `√ν` (`ViscosityScaling.rescale_residual`); then `exists_residual_ge`. -/
theorem exists_residual_ge_at_viscosity (hcone : LeadingStressWeights.FullTrueCone v)
    (upper : ℝ) (B : ℕ) :
    ∃ X ∈ Ioo (NominalConeAssembly.activeLeft W) (NominalConeAssembly.activeRight W),
      ∃ c : ℝ, 0 < c ∧ ∃ q₀ : ℝ, 0 < q₀ ∧
        ∀ ν : ℝ, 0 < ν → ∀ (u : VelocityField) (p : PressureField) (q : ℝ), 0 < q → q ≤ q₀ →
          (∀ θ : ℝ, u =ᶠ[𝓝 ((1 - q, Real.sqrt ν • (planePoint X θ q).2) : SpaceTime)]
            scaledVelocity ν (AnnularSlowBase.velocity H v upper B)) →
          (∀ θ : ℝ, DifferentiableAt ℝ (fun y : Space ↦ p (1 - q, y))
            (Real.sqrt ν • (planePoint X θ q).2)) →
          ∃ θ : ℝ, c * Real.sqrt ν * q ^ (-(3 / 2 + F.data.h)) ≤
            |angularComponent θ (NavierStokesR3.ProblemStatement.navierStokesResidual ν u p
              (1 - q) (Real.sqrt ν • (planePoint X θ q).2))| := by
  obtain ⟨X, hX, c, hc, q₀, hq₀, hb⟩ := exists_residual_ge H v hcone upper B
  refine ⟨X, hX, c, hc, q₀, hq₀, fun ν hν u p q hq hq' hu hp ↦ ?_⟩
  have hs : 0 < Real.sqrt ν := Real.sqrt_pos.2 hν
  obtain ⟨θ, hθ⟩ := hb (rescale (Real.sqrt ν)⁻¹ (Real.sqrt ν) u)
    (rescale ν⁻¹ (Real.sqrt ν) p) q hq hq'
    (fun θ ↦ rescale_inv_eventuallyEq hs.ne' hs.ne' (hu θ))
    (fun θ ↦ rescale_slice_differentiableAt _ _ (hp θ))
  refine ⟨θ, ?_⟩
  have h := residual_rescale_inv 1 hs.ne' u p (1 - q) (planePoint X θ q).2
  rw [mul_one, Real.sq_sqrt hν.le] at h
  rw [h, angularComponent_smul, abs_mul, abs_of_pos hs,
    NavierStokesR3.ProblemStatement.residual_at_viscosity_one]
  calc c * Real.sqrt ν * q ^ (-(3 / 2 + F.data.h))
      = Real.sqrt ν * (c * q ^ (-(3 / 2 + F.data.h))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hθ hs.le

/-- **Every viscosity: every flow that agrees with the rescaled base flow near a point of a
circle.** On a full true cone there are a radius `X` in the active annulus, `c > 0`, `C` and
`q₀ > 0`, those of `exists_residual_bounds`, such that for every viscosity `ν > 0`, every
velocity field `u`, every pressure `p`, every `0 < q ≤ q₀` and every angle `θ`: if `u` agrees
with the rescaled base velocity `√ν u_B (t, x / √ν)` and `p` with the rescaled base pressure
`ν p_B (t, x / √ν)` on a neighbourhood of the point `(1 - q, √ν • (planePoint X θ q).2)`, then
the norm of the Navier–Stokes residual of `(u, p)` at viscosity `ν` at this point lies between
`c √ν q ^ (-(3/2 + h))` and `C √ν q ^ (-(3/2 + h))`. The rescaled fields are
`scaledVelocity ν u_B` and `scaledPressure ν p_B`. The radius and the constants do not depend on
`ν`, `u`, `p`. For `ν = 1` this is `exists_residual_bounds`.
Why it matters: the two-sided rate holds at every viscosity with the same constants.
Proof idea: as for `exists_residual_ge_at_viscosity`, with `exists_residual_bounds`. -/
theorem exists_residual_bounds_at_viscosity (hcone : LeadingStressWeights.FullTrueCone v)
    (upper : ℝ) (B : ℕ) :
    ∃ X ∈ Ioo (NominalConeAssembly.activeLeft W) (NominalConeAssembly.activeRight W),
      ∃ c C : ℝ, 0 < c ∧ ∃ q₀ : ℝ, 0 < q₀ ∧
        ∀ ν : ℝ, 0 < ν → ∀ (u : VelocityField) (p : PressureField) (q : ℝ), 0 < q → q ≤ q₀ →
          ∀ θ : ℝ,
          u =ᶠ[𝓝 ((1 - q, Real.sqrt ν • (planePoint X θ q).2) : SpaceTime)]
            scaledVelocity ν (AnnularSlowBase.velocity H v upper B) →
          p =ᶠ[𝓝 ((1 - q, Real.sqrt ν • (planePoint X θ q).2) : SpaceTime)]
            scaledPressure ν (AnnularSlowBase.pressure H v upper B) →
          c * Real.sqrt ν * q ^ (-(3 / 2 + F.data.h)) ≤
              ‖NavierStokesR3.ProblemStatement.navierStokesResidual ν u p (1 - q)
                (Real.sqrt ν • (planePoint X θ q).2)‖ ∧
            ‖NavierStokesR3.ProblemStatement.navierStokesResidual ν u p (1 - q)
                (Real.sqrt ν • (planePoint X θ q).2)‖ ≤
              C * Real.sqrt ν * q ^ (-(3 / 2 + F.data.h)) := by
  obtain ⟨X, hX, c, C, hc, q₀, hq₀, hb⟩ := exists_residual_bounds H v hcone upper B
  refine ⟨X, hX, c, C, hc, q₀, hq₀, fun ν hν u p q hq hq' θ hu hp ↦ ?_⟩
  have hs : 0 < Real.sqrt ν := Real.sqrt_pos.2 hν
  obtain ⟨hlo, hhi⟩ := hb (rescale (Real.sqrt ν)⁻¹ (Real.sqrt ν) u)
    (rescale ν⁻¹ (Real.sqrt ν) p) q hq hq' θ
    (rescale_inv_eventuallyEq hs.ne' hs.ne' hu) (rescale_inv_eventuallyEq hs.ne' hν.ne' hp)
  have h := residual_rescale_inv 1 hs.ne' u p (1 - q) (planePoint X θ q).2
  rw [mul_one, Real.sq_sqrt hν.le] at h
  rw [h, norm_smul, Real.norm_of_nonneg hs.le,
    NavierStokesR3.ProblemStatement.residual_at_viscosity_one]
  constructor
  · calc c * Real.sqrt ν * q ^ (-(3 / 2 + F.data.h))
        = Real.sqrt ν * (c * q ^ (-(3 / 2 + F.data.h))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hlo hs.le
  · calc Real.sqrt ν * _ ≤ Real.sqrt ν * (C * q ^ (-(3 / 2 + F.data.h))) :=
          mul_le_mul_of_nonneg_left hhi hs.le
      _ = C * Real.sqrt ν * q ^ (-(3 / 2 + F.data.h)) := by ring

variable {u : VelocityField} {p : PressureField} {U : Set SpaceTime} {ν : ℝ}

/-- **Every viscosity: the residual is not bounded near the singular point.** On a full true
cone, let `ν > 0`, let `u` be a velocity field that agrees with the rescaled base velocity
`√ν u_B (t, x / √ν)` (`scaledVelocity ν u_B`) on a neighbourhood of every point with `t < 1` of
a neighbourhood `U` of the singular point `(1, 0)`, and let `p` be a pressure that is
differentiable in space at these points. Then for every bound `M` there is a point of `U` with
`t < 1` where the Navier–Stokes residual of `(u, p)` at viscosity `ν` exceeds `M`. The proof
rescales `(u, p)` to viscosity one (`ViscosityScaling.rescale_residual`) and applies
`residual_unbounded`. Why it matters: the absence of a continuous force at the viscosity `ν`
follows from it (`force_not_continuousAt_at_viscosity`). -/
theorem residual_unbounded_at_viscosity (hcone : LeadingStressWeights.FullTrueCone v)
    (upper : ℝ) (B : ℕ) (hν : 0 < ν) (hU : U ∈ 𝓝 ((1 : ℝ), (0 : Space)))
    (hu : ∀ z ∈ U, z.1 < 1 →
      u =ᶠ[𝓝 z] scaledVelocity ν (AnnularSlowBase.velocity H v upper B))
    (hp : ∀ z ∈ U, z.1 < 1 → DifferentiableAt ℝ (fun y : Space ↦ p (z.1, y)) z.2) (M : ℝ) :
    ∃ z ∈ U, z.1 < 1 ∧
      M < ‖NavierStokesR3.ProblemStatement.navierStokesResidual ν u p z.1 z.2‖ := by
  have hs : 0 < Real.sqrt ν := Real.sqrt_pos.2 hν
  have hc : Continuous fun z : SpaceTime ↦ ((z.1, Real.sqrt ν • z.2) : SpaceTime) :=
    continuous_fst.prodMk (continuous_snd.const_smul (Real.sqrt ν))
  have hU' : (fun z : SpaceTime ↦ ((z.1, Real.sqrt ν • z.2) : SpaceTime)) ⁻¹' U ∈
      𝓝 ((1 : ℝ), (0 : Space)) := by
    refine hc.continuousAt.preimage_mem_nhds ?_
    simpa only [smul_zero] using hU
  obtain ⟨z, hz, ht, hM⟩ := residual_unbounded H v hcone upper B hU'
    (u := rescale (Real.sqrt ν)⁻¹ (Real.sqrt ν) u) (p := rescale ν⁻¹ (Real.sqrt ν) p)
    (fun z hz ht ↦ rescale_inv_eventuallyEq hs.ne' hs.ne'
      (hu (z.1, Real.sqrt ν • z.2) hz ht))
    (fun z hz ht ↦ rescale_slice_differentiableAt _ _ (hp (z.1, Real.sqrt ν • z.2) hz ht))
    (M / Real.sqrt ν)
  refine ⟨(z.1, Real.sqrt ν • z.2), hz, ht, ?_⟩
  have h := residual_rescale_inv 1 hs.ne' u p z.1 z.2
  rw [mul_one, Real.sq_sqrt hν.le] at h
  change M < ‖NavierStokesR3.ProblemStatement.navierStokesResidual ν u p z.1
    (Real.sqrt ν • z.2)‖
  rw [h, norm_smul, Real.norm_of_nonneg hs.le,
    NavierStokesR3.ProblemStatement.residual_at_viscosity_one]
  exact (div_lt_iff₀' hs).1 hM

/-- **Every viscosity: no force that is continuous at the singular point.** On a full true
cone, let `ν > 0`, let `u` be a velocity field that agrees with the rescaled base velocity
`√ν u_B (t, x / √ν)` (`scaledVelocity ν u_B`) on a neighbourhood of every point with `t < 1` of
a neighbourhood `U` of the singular point `(1, 0)`, and let `p` be a pressure that is
differentiable in space at these points. Then no function `f` that equals the Navier–Stokes
residual of `(u, p)` at viscosity `ν` at the points of `U` with `t < 1` is continuous at
`(1, 0)`. In particular no such `f` is smooth. The proof uses only that a function that is
continuous at a point is bounded near it (`residual_unbounded_at_viscosity`).
Why it matters: the forces of Theorem 1.1 are smooth. So a truncation that leaves only the
rescaled base velocity near the singular point has no such force, for any pressure. -/
@[answers truncation : family]
theorem force_not_continuousAt_at_viscosity (hcone : LeadingStressWeights.FullTrueCone v)
    (upper : ℝ) (B : ℕ) (hν : 0 < ν) {f : VelocityField}
    (hU : U ∈ 𝓝 ((1 : ℝ), (0 : Space)))
    (hu : ∀ z ∈ U, z.1 < 1 →
      u =ᶠ[𝓝 z] scaledVelocity ν (AnnularSlowBase.velocity H v upper B))
    (hp : ∀ z ∈ U, z.1 < 1 → DifferentiableAt ℝ (fun y : Space ↦ p (z.1, y)) z.2)
    (hf : ∀ z ∈ U, z.1 < 1 →
      NavierStokesR3.ProblemStatement.navierStokesResidual ν u p z.1 z.2 = f z) :
    ¬ ContinuousAt f ((1 : ℝ), (0 : Space)) :=
  not_continuousAt_of_unbounded fun V hV M ↦ by
    obtain ⟨z, hz, ht, hM⟩ := residual_unbounded_at_viscosity H v hcone upper B hν
      (inter_mem hU hV) (fun z hz ↦ hu z hz.1) (fun z hz ↦ hp z hz.1) M
    exact ⟨z, hz.2, by rwa [← hf z hz.1 ht]⟩

/-- **Every viscosity: not a flow of Theorem 1.1.** On a full true cone, let `ν > 0` and let `u`
be a velocity field that agrees with the rescaled base velocity `√ν u_B (t, x / √ν)`
(`scaledVelocity ν u_B`) on a neighbourhood of every point with `t < 1` of a neighbourhood `U`
of the singular point `(1, 0)`. Then for every pressure `p`, every force `f` and every set `K`
the fields `u`, `p`, `f` do not have the properties of Theorem 1.1 at viscosity `ν`. The proof
uses three of these properties: the pressure is smooth for `0 ≤ t < 1`, the equation holds for
`0 < t < 1`, and the force is continuous at the singular point
(`force_not_continuousAt_at_viscosity`).
Why it matters: a truncation that leaves only the rescaled base velocity near the singular
point is not a flow of Theorem 1.1 at the viscosity `ν`, whatever the pressure and the force. -/
@[answers truncation : family]
theorem not_candidate_at_viscosity (hcone : LeadingStressWeights.FullTrueCone v) (upper : ℝ)
    (B : ℕ) (hν : 0 < ν) (hU : U ∈ 𝓝 ((1 : ℝ), (0 : Space)))
    (hu : ∀ z ∈ U, z.1 < 1 →
      u =ᶠ[𝓝 z] scaledVelocity ν (AnnularSlowBase.velocity H v upper B))
    (p : PressureField) (f : VelocityField) (K : Set Space) :
    ¬ NavierStokesR3.ProblemStatement.CandidateProperties ν u p f K := by
  intro hc
  have hV : U ∩ {z : SpaceTime | 0 < z.1} ∈ 𝓝 ((1 : ℝ), (0 : Space)) :=
    inter_mem hU ((isOpen_lt continuous_const continuous_fst).mem_nhds (by simp))
  exact force_not_continuousAt_at_viscosity H v hcone upper B hν hV
    (fun z hz ht ↦ hu z hz.1 ht)
    (fun z hz ht ↦ (NavierStokesR3.ResidualLine.candidate_regular hc
      (NavierStokesR3.ResidualLine.mem_strip.2 ⟨hz.2, ht⟩)).2)
    (fun z hz ht ↦ hc.navier_stokes z.1 ⟨hz.2, ht⟩ z.2)
    hc.force_smooth.continuous.continuousAt

/-- **No force that is continuous at the singular point.** On a full true cone, let `u` be a
velocity field that agrees with the base velocity `u_B` on a neighbourhood of every point with
`t < 1` of a neighbourhood `U` of the singular point `(1, 0)`, and let `p` be a pressure that is
differentiable in space at these points. Then no function `f` that equals the Navier–Stokes
residual of `(u, p)` at the points of `U` with `t < 1` is continuous at `(1, 0)`. In particular
no such `f` is smooth. The residual is the one at viscosity one, the normalization of the base
flow. This is `force_not_continuousAt_at_viscosity` at `ν = 1`, where the rescaling does
nothing. Why it matters: the forces of Theorem 1.1 are smooth, so the base velocity alone
cannot replace the flow near the singular point (`not_candidate`). -/
theorem force_not_continuousAt (hcone : LeadingStressWeights.FullTrueCone v) (upper : ℝ)
    (B : ℕ) {f : VelocityField} (hU : U ∈ 𝓝 ((1 : ℝ), (0 : Space)))
    (hu : ∀ z ∈ U, z.1 < 1 → u =ᶠ[𝓝 z] AnnularSlowBase.velocity H v upper B)
    (hp : ∀ z ∈ U, z.1 < 1 → DifferentiableAt ℝ (fun y : Space ↦ p (z.1, y)) z.2)
    (hf : ∀ z ∈ U, z.1 < 1 → navierStokesResidual u p z.1 z.2 = f z) :
    ¬ ContinuousAt f ((1 : ℝ), (0 : Space)) :=
  force_not_continuousAt_at_viscosity H v hcone upper B one_pos hU
    (fun z hz ht ↦ by rw [ForceCurl.scaledVelocity_one]; exact hu z hz ht) hp
    (fun z hz ht ↦
      (NavierStokesR3.ProblemStatement.residual_at_viscosity_one u p z.1 z.2).trans
        (hf z hz ht))

/-- **Not a flow of Theorem 1.1.** On a full true cone, let `u` be a velocity field that agrees
with the base velocity `u_B` on a neighbourhood of every point with `t < 1` of a neighbourhood
`U` of the singular point `(1, 0)`. Then for every pressure `p`, every force `f` and every set
`K` the fields `u`, `p`, `f` do not have the properties of Theorem 1.1 at viscosity one. This is
`not_candidate_at_viscosity` at `ν = 1`, where the rescaling does nothing. Why it matters: a
field without the waves and the corrections near the singular point is outside the class of
Theorem 1.1, for every pressure and every force. -/
theorem not_candidate (hcone : LeadingStressWeights.FullTrueCone v) (upper : ℝ) (B : ℕ)
    (hU : U ∈ 𝓝 ((1 : ℝ), (0 : Space)))
    (hu : ∀ z ∈ U, z.1 < 1 → u =ᶠ[𝓝 z] AnnularSlowBase.velocity H v upper B)
    (p : PressureField) (f : VelocityField) (K : Set Space) :
    ¬ NavierStokesR3.ProblemStatement.CandidateProperties 1 u p f K :=
  not_candidate_at_viscosity H v hcone upper B one_pos hU
    (fun z hz ht ↦ by rw [ForceCurl.scaledVelocity_one]; exact hu z hz ht) p f K

end Viscosity

/-! ### The profile of the construction -/

section Selected

variable {u : VelocityField} {p : PressureField} {U : Set SpaceTime}

/-- **The base velocity of the construction: every field that agrees with it near a circle,
every pressure.** The bound `exists_residual_ge` for the profile `SelectedPrimary` of the
construction of Theorem 1.1, with every budget `B`: there are a radius `X` in the active
annulus, `c > 0` and `q₀ > 0` such that for every velocity field `u`, every pressure `p` and
every `0 < q ≤ q₀`: if `u` agrees with the base velocity `u_B = selectedBaseVelocity B` on a
neighbourhood of every point `planePoint X θ q` of the circle `t = 1 - q`, `r = √(2 q X)`,
`z = 0`, and `p` is differentiable in space at every point of the circle, then there is an angle
`θ` such that the angular component of the Navier–Stokes residual of `(u, p)` at
`planePoint X θ q` is at least `c q ^ (-(3/2 + h))` in absolute value, `h = SelectedPrimary.h`.
The constants do not depend on `u` or `p` and are not computed. Viscosity one. -/
theorem selected_exists_residual_ge (B : ℕ) :
    ∃ X ∈ Ioo (NominalConeAssembly.activeLeft SelectedPrimary.nominal)
        (NominalConeAssembly.activeRight SelectedPrimary.nominal),
      ∃ c : ℝ, 0 < c ∧ ∃ q₀ : ℝ, 0 < q₀ ∧
        ∀ (u : VelocityField) (p : PressureField) (q : ℝ), 0 < q → q ≤ q₀ →
          (∀ θ : ℝ, u =ᶠ[𝓝 (planePoint X θ q)] selectedBaseVelocity B) →
          (∀ θ : ℝ, DifferentiableAt ℝ (fun y : Space ↦ p (1 - q, y)) (planePoint X θ q).2) →
          ∃ θ : ℝ, c * q ^ (-(3 / 2 + SelectedPrimary.h)) ≤
            |angularComponent θ (navierStokesResidual u p (planePoint X θ q).1
              (planePoint X θ q).2)| :=
  exists_residual_ge SelectedPrimary.certificate SelectedPrimary.modulation
    SelectedPrimary.profile.fullTrueCone SelectedPrimary.upper B

/-- **The base velocity of the construction: the bound on all small circles in a neighbourhood
of the singular point.** The statement `exists_residual_ge_of_nhds` for the profile
`SelectedPrimary` of the construction of Theorem 1.1, with every budget `B`: there are a radius
`X` in the active annulus and `c > 0` such that for every neighbourhood `U` of the singular
point `(1, 0)` there is `q₁ > 0` with the following property. Let `u` be a velocity field that
agrees with `selectedBaseVelocity B` on a neighbourhood of every point of `U` with `t < 1`, and
let `p` be a pressure that is differentiable in space at these points. Then for every
`0 < q ≤ q₁` there is an angle `θ` such that `planePoint X θ q` lies in `U` and the angular
component of the Navier–Stokes residual of `(u, p)` at this point, where `t = 1 - q`, is at
least `c q ^ (-(3/2 + h))` in absolute value, `h = SelectedPrimary.h`. Viscosity one. -/
theorem selected_exists_residual_ge_of_nhds (B : ℕ) :
    ∃ X ∈ Ioo (NominalConeAssembly.activeLeft SelectedPrimary.nominal)
        (NominalConeAssembly.activeRight SelectedPrimary.nominal),
      ∃ c : ℝ, 0 < c ∧ ∀ U ∈ 𝓝 ((1 : ℝ), (0 : Space)), ∃ q₁ : ℝ, 0 < q₁ ∧
        ∀ (u : VelocityField) (p : PressureField),
          (∀ z ∈ U, z.1 < 1 → u =ᶠ[𝓝 z] selectedBaseVelocity B) →
          (∀ z ∈ U, z.1 < 1 → DifferentiableAt ℝ (fun y : Space ↦ p (z.1, y)) z.2) →
          ∀ q : ℝ, 0 < q → q ≤ q₁ → ∃ θ : ℝ, planePoint X θ q ∈ U ∧
            c * q ^ (-(3 / 2 + SelectedPrimary.h)) ≤
              |angularComponent θ (navierStokesResidual u p (planePoint X θ q).1
                (planePoint X θ q).2)| :=
  exists_residual_ge_of_nhds SelectedPrimary.certificate SelectedPrimary.modulation
    SelectedPrimary.profile.fullTrueCone SelectedPrimary.upper B

/-- **The base flow of the construction: every flow that agrees with it near a point of a
circle.** The bounds `exists_residual_bounds` for the profile `SelectedPrimary` of the
construction of Theorem 1.1, with every budget `B`: there are a radius `X` in the active
annulus, `c > 0`, `C` and `q₀ > 0` such that for every velocity field `u`, every pressure `p`,
every `0 < q ≤ q₀` and every angle `θ`: if `u` agrees with `selectedBaseVelocity B` and `p` with
`selectedBasePressure B` on a neighbourhood of the point `planePoint X θ q`, then the norm of
the Navier–Stokes residual of `(u, p)` at this point lies between `c q ^ (-(3/2 + h))` and
`C q ^ (-(3/2 + h))`, `h = SelectedPrimary.h`. The constants are not computed. Viscosity one. -/
theorem selected_exists_residual_bounds (B : ℕ) :
    ∃ X ∈ Ioo (NominalConeAssembly.activeLeft SelectedPrimary.nominal)
        (NominalConeAssembly.activeRight SelectedPrimary.nominal),
      ∃ c C : ℝ, 0 < c ∧ ∃ q₀ : ℝ, 0 < q₀ ∧
        ∀ (u : VelocityField) (p : PressureField) (q : ℝ), 0 < q → q ≤ q₀ → ∀ θ : ℝ,
          u =ᶠ[𝓝 (planePoint X θ q)] selectedBaseVelocity B →
          p =ᶠ[𝓝 (planePoint X θ q)] selectedBasePressure B →
          c * q ^ (-(3 / 2 + SelectedPrimary.h)) ≤
              ‖navierStokesResidual u p (planePoint X θ q).1 (planePoint X θ q).2‖ ∧
            ‖navierStokesResidual u p (planePoint X θ q).1 (planePoint X θ q).2‖ ≤
              C * q ^ (-(3 / 2 + SelectedPrimary.h)) :=
  exists_residual_bounds SelectedPrimary.certificate SelectedPrimary.modulation
    SelectedPrimary.profile.fullTrueCone SelectedPrimary.upper B

/-- **The base velocity of the construction: the residual is not bounded.** Let `u` be a
velocity field that agrees with `selectedBaseVelocity B` on a neighbourhood of every point with
`t < 1` of a neighbourhood `U` of the singular point `(1, 0)`, and let `p` be a pressure that is
differentiable in space at these points. Then for every bound `M` there is a point of `U` with
`t < 1` where the Navier–Stokes residual of `(u, p)` exceeds `M`. Viscosity one. -/
theorem selected_residual_unbounded (B : ℕ) (hU : U ∈ 𝓝 ((1 : ℝ), (0 : Space)))
    (hu : ∀ z ∈ U, z.1 < 1 → u =ᶠ[𝓝 z] selectedBaseVelocity B)
    (hp : ∀ z ∈ U, z.1 < 1 → DifferentiableAt ℝ (fun y : Space ↦ p (z.1, y)) z.2) (M : ℝ) :
    ∃ z ∈ U, z.1 < 1 ∧ M < ‖navierStokesResidual u p z.1 z.2‖ :=
  residual_unbounded SelectedPrimary.certificate SelectedPrimary.modulation
    SelectedPrimary.profile.fullTrueCone SelectedPrimary.upper B hU hu hp M

/-- **The base velocity of the construction: no force that is continuous at the singular
point.** Let `u` be a velocity field that agrees with `selectedBaseVelocity B` on a
neighbourhood of every point with `t < 1` of a neighbourhood `U` of the singular point `(1, 0)`,
and let `p` be a pressure that is differentiable in space at these points. Then no function `f`
that equals the Navier–Stokes residual of `(u, p)` at the points of `U` with `t < 1` is
continuous at `(1, 0)`. Viscosity one. -/
theorem selected_force_not_continuousAt (B : ℕ) {f : VelocityField}
    (hU : U ∈ 𝓝 ((1 : ℝ), (0 : Space)))
    (hu : ∀ z ∈ U, z.1 < 1 → u =ᶠ[𝓝 z] selectedBaseVelocity B)
    (hp : ∀ z ∈ U, z.1 < 1 → DifferentiableAt ℝ (fun y : Space ↦ p (z.1, y)) z.2)
    (hf : ∀ z ∈ U, z.1 < 1 → navierStokesResidual u p z.1 z.2 = f z) :
    ¬ ContinuousAt f ((1 : ℝ), (0 : Space)) :=
  force_not_continuousAt SelectedPrimary.certificate SelectedPrimary.modulation
    SelectedPrimary.profile.fullTrueCone SelectedPrimary.upper B hU hu hp hf

/-- **The base velocity of the construction: not a flow of Theorem 1.1.** Let `u` be a velocity
field that agrees with `selectedBaseVelocity B` on a neighbourhood of every point with `t < 1`
of a neighbourhood `U` of the singular point `(1, 0)`. Then for every pressure `p`, every force
`f` and every set `K` the fields `u`, `p`, `f` do not have the properties of Theorem 1.1 at
viscosity one. -/
theorem selected_not_candidate (B : ℕ) (hU : U ∈ 𝓝 ((1 : ℝ), (0 : Space)))
    (hu : ∀ z ∈ U, z.1 < 1 → u =ᶠ[𝓝 z] selectedBaseVelocity B) (p : PressureField)
    (f : VelocityField) (K : Set Space) :
    ¬ NavierStokesR3.ProblemStatement.CandidateProperties 1 u p f K :=
  not_candidate SelectedPrimary.certificate SelectedPrimary.modulation
    SelectedPrimary.profile.fullTrueCone SelectedPrimary.upper B hU hu p f K

/-- **The base velocity of the construction at every viscosity: no force that is continuous at
the singular point.** Let `ν > 0`, let `u` be a velocity field that agrees with
`scaledVelocity ν (selectedBaseVelocity B)`, the base velocity of the construction rescaled to
the viscosity `ν` by (10.22), on a neighbourhood of every point with `t < 1` of a neighbourhood
`U` of the singular point `(1, 0)`, and let `p` be a pressure that is differentiable in space at
these points. Then no function `f` that equals the Navier–Stokes residual of `(u, p)` at
viscosity `ν` at the points of `U` with `t < 1` is continuous at `(1, 0)`. -/
theorem selected_force_not_continuousAt_at_viscosity (B : ℕ) {ν : ℝ} (hν : 0 < ν)
    {f : VelocityField} (hU : U ∈ 𝓝 ((1 : ℝ), (0 : Space)))
    (hu : ∀ z ∈ U, z.1 < 1 → u =ᶠ[𝓝 z] scaledVelocity ν (selectedBaseVelocity B))
    (hp : ∀ z ∈ U, z.1 < 1 → DifferentiableAt ℝ (fun y : Space ↦ p (z.1, y)) z.2)
    (hf : ∀ z ∈ U, z.1 < 1 →
      NavierStokesR3.ProblemStatement.navierStokesResidual ν u p z.1 z.2 = f z) :
    ¬ ContinuousAt f ((1 : ℝ), (0 : Space)) :=
  force_not_continuousAt_at_viscosity SelectedPrimary.certificate SelectedPrimary.modulation
    SelectedPrimary.profile.fullTrueCone SelectedPrimary.upper B hν hU hu hp hf

/-- **The base velocity of the construction at every viscosity: not a flow of Theorem 1.1.** Let
`ν > 0` and let `u` be a velocity field that agrees with
`scaledVelocity ν (selectedBaseVelocity B)` on a neighbourhood of every point with `t < 1` of a
neighbourhood `U` of the singular point `(1, 0)`. Then for every pressure `p`, every force `f`
and every set `K` the fields `u`, `p`, `f` do not have the properties of Theorem 1.1 at
viscosity `ν`. -/
theorem selected_not_candidate_at_viscosity (B : ℕ) {ν : ℝ} (hν : 0 < ν)
    (hU : U ∈ 𝓝 ((1 : ℝ), (0 : Space)))
    (hu : ∀ z ∈ U, z.1 < 1 → u =ᶠ[𝓝 z] scaledVelocity ν (selectedBaseVelocity B))
    (p : PressureField) (f : VelocityField) (K : Set Space) :
    ¬ NavierStokesR3.ProblemStatement.CandidateProperties ν u p f K :=
  not_candidate_at_viscosity SelectedPrimary.certificate SelectedPrimary.modulation
    SelectedPrimary.profile.fullTrueCone SelectedPrimary.upper B hν hU hu p f K

end Selected

end NavierStokes.Experiments.BandCut
