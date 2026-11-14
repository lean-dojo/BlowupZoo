/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.Iteration.Endpoint.Spacetime
import NavierStokes.Analysis.Generic.EndpointExtension
import PDE.Common.Euclidean

/-!
# Smooth extension of a closed-past space-time field

A field `f` that is smooth on the closed past `{t ≤ T} × ℝ³` extends to a smooth field on all
of space-time: glue `f` to the Taylor-Borel realization of its one-sided normal time jets
`∂ₜⁿ f(T, ·)` and cut off after time `T + 1`. This is the extension step used to continue the
residual force smoothly through the singular time (Section 10, Lemma 10.3) and to extend the
slow base past its endpoint.

The gluing argument itself is `GenericEndpointExtension.Gluing`, stated for `ℝ × X` with `X`
any finite-dimensional space; here it is specialized to `X = ℝ³` and the closed past
`SpacetimeEndpoint.closedPast T`. The one statement specific to the physical space is
`smoothExtension_unit_periods`: the extension of a field that is periodic in the unit spatial
directions is again periodic.

## Main definitions

* `smoothExtension`: the smooth extension of a field smooth on the closed past.

## Main results

* `smoothExtension_contDiff`: the extension is smooth on all of space-time.
* `smoothExtension_eqOn_past`: it agrees with the field on the closed past.
* `smoothExtension_iteratedFDeriv`: its derivatives there are the one-sided derivatives.
* `smoothExtension_unit_periods`: it keeps unit spatial periods.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Lemma 10.3: the extension (10.11) past `t = 1` with compact time support.
-/

noncomputable section

open Set Filter
open scoped Topology ContDiff

namespace NavierStokes.SpacetimeGluing

open ProblemStatement

/-- The closed past `{t ≤ T} × ℝ³`. -/
abbrev past (T : ℝ) : Set SpaceTime := SpacetimeEndpoint.closedPast T

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

section Complete

variable [CompleteSpace V]

/-- The smooth extension of a field `f` that is smooth on the closed past: `f` for `t ≤ T`, and
the Taylor-Borel realization of the normal jets of `f` at `t = T` for `t > T`. -/
def smoothExtension (T : ℝ) (f : SpaceTime → V) (hf : ContDiffOn ℝ ∞ f (past T)) :
    SpaceTime → V :=
  GenericEndpointExtension.Gluing.smoothExtension T f hf

/-- The extension is smooth on all of space-time. -/
theorem smoothExtension_contDiff {T : ℝ} {f : SpaceTime → V}
    (hf : ContDiffOn ℝ ∞ f (past T)) : ContDiff ℝ ∞ (smoothExtension T f hf) :=
  GenericEndpointExtension.Gluing.smoothExtension_contDiff hf

omit [CompleteSpace V] in
/-- The extension agrees with `f` on the closed past. -/
theorem smoothExtension_eqOn_past {T : ℝ} {f : SpaceTime → V}
    (hf : ContDiffOn ℝ ∞ f (past T)) : EqOn (smoothExtension T f hf) f (past T) :=
  GenericEndpointExtension.Gluing.smoothExtension_eqOn_past hf

omit [CompleteSpace V] in
/-- The extension vanishes from time `T + 1` on. -/
theorem smoothExtension_zero_from {T : ℝ} {f : SpaceTime → V}
    (hf : ContDiffOn ℝ ∞ f (past T)) {t : ℝ} (ht : T + 1 ≤ t) (x : ℝ^3) :
    smoothExtension T f hf (t, x) = 0 :=
  GenericEndpointExtension.Gluing.smoothExtension_zero_from hf ht x

/-- On the closed past, boundary included, every derivative of the extension equals the
one-sided derivative of `f` within the past. -/
theorem smoothExtension_iteratedFDeriv {T : ℝ} {f : SpaceTime → V}
    (hf : ContDiffOn ℝ ∞ f (past T)) (n : ℕ) {z : SpaceTime} (hz : z ∈ past T) :
    iteratedFDeriv ℝ n (smoothExtension T f hf) z = iteratedFDerivWithin ℝ n f (past T) z :=
  GenericEndpointExtension.Gluing.smoothExtension_iteratedFDeriv hf n hz

omit [CompleteSpace V] in
/-- If `f` is periodic in the unit spatial directions on the past, so is its extension, at
every time. -/
theorem smoothExtension_unit_periods {T : ℝ} {f : SpaceTime → V}
    (hf : ContDiffOn ℝ ∞ f (past T))
    (hperiod : UnitSpatialPeriodsOn (Iic T) f) :
    UnitSpatialPeriodsOn univ (smoothExtension T f hf) := by
  intro t _ x i
  exact GenericEndpointExtension.Gluing.smoothExtension_add_period hf (coordinateVector i)
    (fun s hs y ↦ hperiod s hs y i) t x

end Complete

end NavierStokes.SpacetimeGluing
