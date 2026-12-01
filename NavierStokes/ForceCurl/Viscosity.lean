/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
import NavierStokes.ForceCurl.Force
import NavierStokes.ForceCurl.Gauge
import NavierStokes.Quantitative.Theorem
import Questions.NavierStokes

/-!
# The curl of the force of a flow with gaps: every pressure, every viscosity (rescaled velocity)

## Motivation

Questions `force` and `analytic` (Hou's second and third questions; thought experiments
`no-force`, `analytic-force`): can another pressure remove the force of the blowup near the
singular point, and can the force be real-analytic there? This module answers both for the
velocities of the construction whose schedule of cutoff scales has gaps, at every positive
viscosity. For EVERY pressure, force and compact set with which such a velocity has the
properties of Theorem 1.1, the curl of the force is bounded below at a point of every band
beyond the first cutoff, and the force is of no Gevrey class and not real-analytic at the
singular point. With no pressure is the velocity an unforced local singularity there.

## The idea

The velocity is fixed; the pressure and the force are arbitrary. Before the singular time the
curl in space of the force does not depend on the pressure: the velocity fixes it. So it is
enough to bound the curl of one force, the force of the construction at viscosity one. The
preceding module does this in every band beyond the first cutoff. The rescaling to a viscosity
`ν`, `u_ν (t, x) = √ν u (t, x / √ν)`, multiplies a field by `√ν` and dilates space by `√ν`. The
two cancel in the curl: the curl of the rescaled force at the dilated point is the curl of the
force of viscosity one. So no power of `ν` multiplies the lower bound, and one schedule, one
constant and the same thresholds serve every viscosity.

The force of the construction is flat at the singular point `(1, 0)`. So its curl is flat
there, and so is the curl of the force of every pressure. A function that is flat at a point
and at least `exp (-C l²)` at points of the bands `l`, which tend to the point, is of no Gevrey
class near it and is not real-analytic there. This gives the clauses for the curl, and then
for the force: a Gevrey class or analyticity of the force would pass to its curl. With the
bound in every band from some band on, the same argument is quantitative: it bounds the
derivatives of the curl from below on every ball around the singular point.

The points of the bands enter every backward parabolic cylinder below the singular point. If a
pressure made the rescaled velocity solve the equations without force on such a cylinder, the
curl of the residual with the pressure of the construction would vanish there. So no pressure
does, and the velocity is not an unforced local singularity.

In Lean the velocity is named: for a schedule `a`, `StageWindow.velocity B N0 hN a` is the
compact velocity of Proposition 10.1 for the stages of the construction with budget `B` and
threshold `N0`, summed with the cutoffs of `a`, and the rescaling (10.22) of the paper gives
the rescaled named velocity `scaledVelocity ν (StageWindow.velocity B N0 hN a)`. The statement
at a viscosity `ν` is about the velocity rescaled to `ν`, not about one velocity at every
viscosity. The gap hypotheses are those of `NavierStokes.GappedFlow`: one `γ > 2` with
`γ a_J ≤ a_(J+1)`, and every scale above a threshold of its stage. The class of the pressures
and forces is large: `CandidateProperties.gauge` gives `p' = p - ψ`, `f' = f - ∇ψ` for every
smooth `ψ` with compact support in positive time. The rescaled fields of the construction have
the force `scaledVelocity ν f` (`ViscosityScaling.candidate_at_viscosity`). The facts that do
not depend on the construction are in `NavierStokes.ForceCurl.Gauge`.

## Main results

* **family** `NavierStokes.ForceCurl.exists_not_gevreyAt_of_gaps`: above the geometric
  threshold there is `C ≥ 1` such that for every ratio `γ > 2` there are thresholds `N J` with
  the following property. Let `a` be a schedule with `Flow B N0 hN a f` for some force `f` (the
  fields of `a` have the properties of Theorem 1.1 at viscosity one with a force that is flat at
  `(1, 0)`), `2^(N J) ≤ a_J` and `γ a_J ≤ a_(J+1)` for every stage `J`, let `ν > 0`, and let
  `u_ν` be the rescaled named velocity. For EVERY pressure `p'`, force `f'` and set `K'` that
  give `u_ν` the properties of Theorem 1.1 at viscosity `ν`:
  (i) `CurlLowerAt ν f' C n` in every band `n` with `3 a₀ < 2^(n+1)`: the spatial curl of `f'`
  has norm at least `Q_n^(-(2 + 2h)) exp (-C n²)` at a point of the plane `z = 0` with
  `0 < t < 1`;
  (ii) the spatial curl of `f'` is flat at `(1, 0)`;
  (iii) the spatial curl of `f'`, and `f'`, are of Gevrey class `s` near `(1, 0)` for no real
  `s` and are not real-analytic at `(1, 0)`, as functions of `(t, x)`; and for every `A > C`
  and every `ρ > 0` the derivatives of the curl grow on the ball of radius `ρ` around `(1, 0)`:
  every bound for the derivative of order `m` is at least `m! C₀⁻ᵐ exp (κ m² - A / 4)` for all
  large `m`, with `C₀ = √(2 ν X_b + 1) 2^(1/2 - h)` and `κ = ((1/2 - h) log 2)² / (4 A)`
  (`GappedFlow.DerivativeGrowth`, through `CurlLowerAt.derivativeGrowth`).
  And (iv) for every radius `r > 0` and EVERY pressure `q` whose spatial slices are `C²` at the
  points of the backward parabolic cylinder of radius `r` below `(1, 0)`, the residual at
  viscosity `ν` of `u_ν` with `q` is not zero at a point of the cylinder; hence, for EVERY
  pressure `q` and every radius `r`, `u_ν` with `q` is not an unforced local singularity at
  viscosity `ν` on the cylinder of radius `r` below `(1, 0)`.
  The thresholds depend on `γ` and are not evaluated, and the gap hypotheses are not
  established for the schedule that `NavierStokesR3.breakdown` selects.
* **family** `NavierStokes.ForceCurl.exists_not_gevreyAt_of_gaps_one`: the case `ν = 1`, stated
  for the velocity `StageWindow.velocity B N0 hN a` itself, without the rescaling.
* **construction** `NavierStokes.ForceCurl.exists_flow_curl`: schedules with these properties
  exist. Above the geometric threshold there is `C ≥ 1` such that for every `lower` and every
  gap function `G` there is ONE schedule `a` with `lower ≤ a₀`, `G j (a_j) ≤ a_(j+1)` and
  `3 a_j ≤ a_(j+1)` whose fields have `Flow` with some force, whose rescaled fields have the
  properties of Theorem 1.1 with some force at every `ν > 0`, and for which (i) to (iv) hold
  for every pressure at every `ν > 0`.
* **construction** `NavierStokes.ForceCurl.selected_exists_flow_curl`: for the budget and the
  threshold of the construction behind Theorem 1.1, ONE schedule has, at every viscosity,
  (i) to (iv) for every pressure and the conclusions of
  `NavierStokesR3.breakdown_quantitative` for the pressure of the construction (no global
  smooth solution of bounded energy from rest, and `QuantitativeProperties`), with the fields
  `scheduleVelocity ν a`, `schedulePressure ν a`. It is not claimed to be the schedule that
  either theorem asserts.
* **all** `NavierStokes.ForceCurl.not_localSingularity_of_curlLowerAt`: for every flow
  `(u, p, f)` with the properties of Theorem 1.1 at a viscosity `ν > 0`: if `CurlLowerAt ν f C n`
  holds in every band from some band on, then `u` with any pressure is not an unforced local
  singularity at viscosity `ν` on the backward parabolic cylinder of any radius below `(1, 0)`.
* **all** `NavierStokes.ForceCurl.exists_residual_ne_zero_of_residual_curlLowerAt`,
  `NavierStokes.ForceCurl.not_localSingularity_of_residual_curlLowerAt`: for `ν > 0`, every
  velocity `u` and every pressure `p` whose spatial slices at the times `0 < t < 1` are `C²`: if
  `CurlLowerAt ν` holds for the residual of `(u, p)` in every band from some band on, then for
  every radius `r > 0` and every pressure `q` whose spatial slices are `C²` at the points of the
  backward parabolic cylinder of radius `r` below `(1, 0)` (in particular every pressure that
  is smooth on that cylinder), the residual of `(u, q)` is not zero at some point of that
  cylinder; hence `u` with any pressure is not an unforced local singularity at viscosity `ν`
  on the cylinder of any radius below `(1, 0)`. No property of Theorem 1.1 is asked.
* **general lemma** `NavierStokes.ForceCurl.spatialCurl_rescale`: for every field `g` and all real
  `a`, `b`, the spatial curl of `(t, x) ↦ a g (t, b x)` at `(t, x)` is `a b` times the spatial curl
  of `g` at `(t, b x)`. No differentiability is asked.
* **general lemma** `NavierStokes.ForceCurl.spatialCurl_scaledVelocity`,
  `NavierStokes.ForceCurl.spatialCurl_scaledVelocity_point`,
  `NavierStokes.ForceCurl.CurlLowerAt.at_viscosity`: for `ν > 0` and every field `g`, the
  spatial curl of `scaledVelocity ν g` at `(t, x)` is the spatial curl of `g` at `(t, x / √ν)`,
  and the rescaling carries `CurlLowerAt 1 g C n` to `CurlLowerAt ν (scaledVelocity ν g) C n`.

## Relations

* Used here: `NavierStokes.ForceCurl.exists_curl_ge_of_gaps` (the lower bound for the force of
  the construction at viscosity one), `NavierStokes.ForceCurl.curl_force_gauge` (another
  pressure), `NavierStokes.ForceCurl.not_gevreyAt_of_curl_band_lower` (no Gevrey class, no
  analyticity), `NavierStokes.ForceCurl.CurlLowerAt.derivativeGrowth` (the growth of the
  derivatives) and `NavierStokes.ForceCurl.exists_residual_ne_zero_of_residual_curl_ne_zero`
  with `NavierStokes.ForceCurl.exists_mem_cylinder_of_band` (the backward cylinders).
* Corollaries: `exists_not_gevreyAt_of_gaps_one` is the case `ν = 1` of
  `exists_not_gevreyAt_of_gaps`. `exists_flow_curl` and `selected_exists_flow_curl` apply
  `exists_not_gevreyAt_of_gaps` to a schedule of `NavierStokes.GappedFlow.exists_flow_of_gaps`.
  `not_localSingularity_of_curlLowerAt` is the corollary for a force of
  `not_localSingularity_of_residual_curlLowerAt`, which is the corollary of
  `exists_residual_ne_zero_of_residual_curlLowerAt`.
* Earlier results of this repository. The bound of `NavierStokes.GappedFlow` for the pressure of
  the construction (`NavierStokes.GappedFlow.exists_oscillation_of_gaps`: the radial component
  of the force oscillates in the angle) is extended here: the estimate is the same one
  derivative up, and the two are one result, not two.
  `NavierStokesR3.QuantitativeProperties.force_derivative_ge` has the growth of the derivatives
  for the force itself, with the pressure of the construction; here it is for the curl of the
  force, for every pressure, by the same lemma (`GappedFlow.exists_le_iteratedFDeriv_bound`).
  The older statement that the force of a schedule with gaps, with the pressure of the
  construction, is not zero near the singular point (`GappedFlow.LowerOnBands` for the force,
  `NavierStokesR3.QuantitativeProperties.force_lowerOnBands`) has the weaker conclusion: here
  the pressure is arbitrary and the curl is bounded below, so for no admissible pressure is the
  force zero, or a gradient, on a backward cylinder below the singular point (the residual
  clause of `exists_not_gevreyAt_of_gaps`). The stage thresholds of the two statements come
  from two existence statements and need not agree, so neither statement is a case of the
  other; `selected_exists_flow_curl` takes a schedule above both sets of thresholds, for which
  both hold.
* What is known on paper. For flows with the two structural properties of Constantin, Ignatova
  and Vicol (of the two, the anisotropic bounds for the angular mean are not a Lean theorem for
  this velocity; an axisymmetric core is, `GappedFlow.Flow.exists_core`, and its agreement with
  the hypothesis of that paper is not checked here), the force is not real-analytic (their
  Theorem 1.1, by contraposition) and its curl vanishes on no cylinder at the singular point
  (Giménez, Corollaries 3 and 4; Ingimarson, Kukavica and Xu). So the clause on analyticity and
  the statement on local singularities are known mathematics; here they are corollaries of the
  lower bound and use neither paper. The criterion that a flat function with lower bounds
  `exp (-C l²)` on the bands is of no Gevrey class is Remark 5.3 of Giménez, which leaves the
  lower bound open. This folder adds the lower bound for the curl and, from it, the exclusion
  of every Gevrey class for every pressure. The clause on the growth of the derivatives of the
  curl is the quantitative form of the exclusion of the Gevrey classes.
* Links proved in `NavierStokes.ForceCurl.Relations`: `not_localSingularity_of_curlLowerAt` is
  a case of `NavierStokes.ForceCurl.not_localSingularity_of_curl_ne_zero`, because lower bounds
  in the bands give nonzero curl in every backward cylinder
  (`NavierStokes.ForceCurl.exists_curl_ne_zero_of_curlLowerAt`); and
  `NavierStokes.ForceCurl.exists_force_ne_zero_of_gaps`, a corollary of
  `exists_not_gevreyAt_of_gaps`: for no pressure does a force of the velocity vanish on a
  backward cylinder below the singular point.
* Used later: `NavierStokes.ForceCurl.Truncated` has the statements for the cut sums of every
  schedule, through `CurlLowerAt.at_viscosity` and
  `exists_residual_ne_zero_of_residual_curlLowerAt`.
  `NavierStokes.AnalyticForce.not_analyticAt_of_gaps` extends the clause "the force is not
  real-analytic" to every smooth pressure and force of the velocity
  (`NavierStokes.AnalyticForce.IsForce`), and
  `NavierStokes.AnalyticForce.not_analyticAt_of_gaps_of_candidate` proves that the clause here
  is a case of it.

## What stays open

Unrestricted claims about the values or the regularity of the force can depend on its extension
after time one or on a pressure gradient (the properties of Theorem 1.1 do not prescribe the
force after time one, and a change of the pressure changes the force by a gradient). Neither
change can create or remove the lower bound for the spatial curl at times before one that is
proved here: at these times the curl of the force is a function of the velocity alone. Without
the name of the velocity the bound for the curl would still be weak, because the velocity
itself could be changed. The conclusions on Gevrey classes and analyticity are derived from
this lower bound and from the flatness of the curl; they hold for the curl of the force, and
therefore for the force, of every pressure.

The schedule satisfies gap hypotheses: one `γ > 2` with `γ a_J ≤ a_(J+1)` for every stage, and
each scale above a threshold of its stage that depends on `γ`. These hypotheses have not been
established for the schedule selected by `NavierStokesR3.breakdown`, so nothing is proved for
its fields: its recorded bound `2 a_J ≤ a_(J+1)` does not ensure an open interval between the
cutoffs. The lower bound is not proved for a schedule whose ratios are not bounded away from `2`,
for every flow with the properties of Theorem 1.1, or for another construction. The existence forms
assert a schedule of their own: no comparison with the schedule selected by `breakdown` is
proved, and the schedule of `selected_exists_flow_curl` is not claimed to be the one that
`NavierStokesR3.breakdown_quantitative` asserts; it has the conclusions of that theorem. At a
viscosity `ν` the velocity is the rescaling of the velocity of viscosity one; nothing is proved
for a velocity that is not such a rescaling.

The lower bound holds at one point of each band `n` with `3 a₀ < 2^(n+1)`, on the plane `z = 0`;
the bands with `2^(n+1) ≤ 3 a₀` are not covered, and the covered ones have `n > 5 × 10⁶⁹`
(`GappedFlow.Schedule.lt_band`). The number `exp (-C n²)` decays faster than every power of
`Q_n`, and `Q_n^(-(2 + 2h))` is the factor between the curl in the chart of band `n` and the curl
in space (`chartCurl_point`), not growth. The constant `C`, the thresholds and the schedules of
the existence forms come from existence statements and are not evaluated. The force of another
pressure need not be flat at `(1, 0)`: the gradient of a smooth potential of compact support in
positive time can be subtracted (`CandidateProperties.gauge` of `NavierStokes.Relax.Work`), and
it need not vanish at `(1, 0)`. This example is on paper, not a Lean statement. Only the spatial
curl is flat for every pressure. Gevrey classes and analyticity are meant for functions of
`(t, x)` together, on balls around `(1, 0)`. The growth of the derivatives of the curl is for
bounds on a ball, for the derivatives in `(t, x)` together; the order from which it holds
depends on the ball, on `A` and on the force and is not evaluated, and nothing is said about
the derivatives in space alone. The clause on the residual and the clause on local
singularities are for the point `(1, 0)` and for whole backward cylinders. The first asks that
the spatial slices of the pressure are `C²` at the points of the cylinder; the second is for the
definition `NavierStokesR3.Reduction.LocalSingularity`, which asks that the velocity and the
pressure are smooth and solve the unforced equations on the whole backward cylinder. Nothing is
said about other points `(1, x₀)`, or about weaker notions of a solution near the point.

## Implementation notes

Each theorem on every pressure exists once, for every viscosity; the only statement at viscosity
one is `exists_not_gevreyAt_of_gaps_one`, a corollary that reads without `scaledVelocity`. The
conclusions are clauses of one theorem (`exists_not_gevreyAt_of_gaps` for every schedule with
the gap hypotheses, `exists_flow_curl` for one schedule), so they hold with one constant, the
same thresholds and one schedule; there is no separate theorem for the residual on backward
cylinders or for the local singularities, only the lemma
`exists_residual_ne_zero_of_residual_curlLowerAt` and its corollaries
`not_localSingularity_of_residual_curlLowerAt` and, for a force,
`not_localSingularity_of_curlLowerAt`, whose lower bounds are a hypothesis. The
existence forms keep two clauses that make the universally quantified clauses non-vacuous: the
fields of the schedule have `Flow` with some force at viscosity one, and at every viscosity the
rescaled velocity has the properties of Theorem 1.1 with the rescaled pressure of the
construction, some force and some compact set. The schedule of `selected_exists_flow_curl` is
taken above the thresholds of `exists_not_gevreyAt_of_gaps` and above those of
`GappedFlow.exists_oscillation_of_gaps`, the two statements with thresholds that are used.
The supporting lemma `scaledVelocity_one` says that the rescaling to viscosity one is the
identity.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Theorem 1.1; Proposition 10.1: the compact fields; (10.22): the rescaling to viscosity `ν`.
* P. Constantin, M. Ignatova, V. Vicol, *Regularity of asymptotically axisymmetric solutions to
  the 3D Navier–Stokes equations with analytic forcing*, arXiv:2609.20803. Theorem 1.1, by
  contraposition: on paper, under their two structural properties, the force is not
  real-analytic.
* B. Ingimarson, I. Kukavica, Q. Xu, *Regularity of asymptotically axisymmetric Navier–Stokes
  flows with rotationally invariant curl of the force*, arXiv:2610.25531. Theorem 1.
* D. Giménez, *A quasianalytic obstruction for flat forcing at the singular point of the OpenAI
  Navier–Stokes construction*, Zenodo, doi:10.5281/zenodo.22925482. Remark 5.3: the criterion
  for Gevrey classes; the lower bound is left open there.
* D. Giménez, *Rotation invariance of the curl of the force replaces analyticity in the
  regularity theorem of Constantin, Ignatova and Vicol*, Zenodo, doi:10.5281/zenodo.23021281.
  Corollaries 3 and 4: on paper, under the two structural properties, the curl of the force
  vanishes on no cylinder at the singular point.
-/

noncomputable section

namespace NavierStokes.ForceCurl

open Set Filter ProblemStatement CorrectionInitialization
open PhysicalOscillation (point)
open GappedFlow (Flow)
open NavierStokesR3.ViscosityScaling (rescale scaledVelocity scaledPressure)

variable {B N0 : ℕ} {hN : SelectedCarrierGeometry.geometricThreshold ≤ N0} {a : ℕ → ℕ}

/-! ## The spatial curl of a rescaled field -/

/-- **The spatial curl of a rescaled field.** For all real `a`, `b` and every field `g`, the
spatial curl of `(t, x) ↦ a g (t, b x)` at `(t, x)` is `a b` times the spatial curl of `g` at
`(t, b x)`. No differentiability is asked.

Why it matters: the rescaling (10.22) to a viscosity `ν` has `a = √ν` and `b = 1 / √ν`, so the
factor is one. The lower bound for the curl of the force then holds at every viscosity with the
same constant and no power of `ν` (`spatialCurl_scaledVelocity`, `CurlLowerAt.at_viscosity`).
Proof idea: the derivative in space of the rescaled field is `a b` times the derivative of the
field at the dilated point, also where the field is not differentiable, and the curl is a
linear function of this derivative. -/
@[answers force : lemma]
theorem spatialCurl_rescale (a b : ℝ) (g : VelocityField) (t : ℝ) (x : ℝ^3) :
    SpatialCurl.spatialCurl (rescale a b g) (t, x) =
      (a * b) • SpatialCurl.spatialCurl g (t, b • x) := by
  change Core.SpatialCurl.curlLinear (spatialDerivative (rescale a b g) t x) =
    (a * b) • Core.SpatialCurl.curlLinear (spatialDerivative g t (b • x))
  rw [NavierStokesR3.AxisCurl.spatialDerivative_rescale, map_smul]

/-- **The curl of a field rescaled to viscosity `ν`.** For `ν > 0` and every field `g`, the
spatial curl of `scaledVelocity ν g` at `(t, x)` is the spatial curl of `g` at `(t, x / √ν)`:
the amplitude `√ν` and the dilation `1 / √ν` of (10.22) cancel.

Why it matters: the curl of the rescaled force is the curl of the force of viscosity one at
the dilated point, so one lower bound serves every viscosity.
Proof idea: `spatialCurl_rescale` with `a = √ν` and `b = 1 / √ν`, whose product is one. -/
theorem spatialCurl_scaledVelocity {ν : ℝ} (hν : 0 < ν) (g : VelocityField) (t : ℝ) (x : ℝ^3) :
    SpatialCurl.spatialCurl (scaledVelocity ν g) (t, x) =
      SpatialCurl.spatialCurl g (t, (Real.sqrt ν)⁻¹ • x) := by
  unfold scaledVelocity
  rw [spatialCurl_rescale, mul_inv_cancel₀ (Real.sqrt_pos.2 hν).ne', one_smul]

/-- The curl of a field rescaled to viscosity `ν > 0`, at the dilated point of the plane `z = 0`:
the spatial curl of `scaledVelocity ν g` at `point t (√ν r) θ 0` is the spatial curl of `g` at
`point t r θ 0`.

Why it matters: the point of the predicate `CurlLowerAt` lies on the plane `z = 0`; this is
the form of `spatialCurl_scaledVelocity` that `CurlLowerAt.at_viscosity` uses.
Proof idea: `spatialCurl_scaledVelocity` at the point with radius `√ν r`; the dilation by
`1 / √ν` brings the radius back to `r` and keeps the plane and the angle. -/
theorem spatialCurl_scaledVelocity_point {ν : ℝ} (hν : 0 < ν) (g : VelocityField) (t r θ : ℝ) :
    SpatialCurl.spatialCurl (scaledVelocity ν g) (point t (Real.sqrt ν * r) θ 0) =
      SpatialCurl.spatialCurl g (point t r θ 0) := by
  have hs : 0 < Real.sqrt ν := Real.sqrt_pos.2 hν
  change SpatialCurl.spatialCurl (scaledVelocity ν g) (t,
    AxisymmetricResidual.pack (Real.sqrt ν * r * Real.cos θ) (Real.sqrt ν * r * Real.sin θ) 0) =
    _
  rw [spatialCurl_scaledVelocity hν, mul_assoc, mul_assoc, StageWindow.inv_smul_pack hs.ne']
  rfl

/-- The rescaling (10.22) to viscosity one is the identity. -/
theorem scaledVelocity_one (g : VelocityField) : scaledVelocity 1 g = g := by
  funext z
  simp [scaledVelocity, rescale]

/-- **The rescaling keeps the lower bound in a band.** If the spatial curl of `g` is bounded
below in band `n` at viscosity one, the spatial curl of its rescaling (10.22) to the viscosity
`ν > 0` is bounded below in band `n` at viscosity `ν`, with the same constant: the point
`(t, r, θ, 0)` becomes `(t, √ν r, θ, 0)`, and the curl there is the same.

Why it matters: the constant and the thresholds of the lower bound are chosen at viscosity
one, before `ν`. So one schedule and one constant serve every viscosity
(`exists_not_gevreyAt_of_gaps`, `exists_curl_ge_truncated_viscosity`). -/
theorem CurlLowerAt.at_viscosity {g : VelocityField} {C : ℝ} {n : ℕ} (h : CurlLowerAt 1 g C n)
    {ν : ℝ} (hν : 0 < ν) : CurlLowerAt ν (scaledVelocity ν g) C n := by
  obtain ⟨t, r, θ, ht0, ht, hr, hT, hρ, hb⟩ := h
  have hs : 0 < Real.sqrt ν := Real.sqrt_pos.2 hν
  rw [Real.sqrt_one, div_one] at hρ
  refine ⟨t, Real.sqrt ν * r, θ, ht0, ht, mul_pos hs hr, hT, ?_, ?_⟩
  · rw [mul_div_cancel_left₀ r hs.ne']
    exact hρ
  · rw [spatialCurl_scaledVelocity_point hν]
    exact hb

/-! ## Lower bounds in the bands exclude an unforced local singularity -/

/-- **Lower bounds for the curl of the residual in the bands: no smooth pressure makes the
velocity solve the unforced equations below the singular point.** Let `ν > 0`, let `p` be a
pressure whose spatial slices at the times `0 < t < 1` are `C²`, and let `CurlLowerAt ν` hold for
the Navier–Stokes residual of `(u, p)` at viscosity `ν` in every band `n ≥ n₁`. Then for every
radius `r > 0` and every pressure `q` whose spatial slices are `C²` at the points of the
backward parabolic cylinder of radius `r` below the point `(1, 0)` (in particular every pressure
that is smooth on that cylinder), there is a point of that cylinder where the residual of
`(u, q)` at viscosity `ν` is not zero. The points of `CurlLowerAt` enter every cylinder below
`(1, 0)` (`CurlLowerAt.frequently`, `exists_mem_cylinder_of_band`), the curl of the residual of
`(u, p)` is not zero at them, and where the residual of `(u, q)` vanished on the cylinder this
curl would vanish (`exists_residual_ne_zero_of_residual_curl_ne_zero`). No property of
Theorem 1.1 is asked: no force, no equation for `(u, p)` and no regularity of `u`. The lower
bounds are a hypothesis.

Why it matters: it is the one step from the bounds in the bands to the backward cylinders. It
gives the residual clause of `exists_not_gevreyAt_of_gaps` and the statement for the cut sums
(`exists_residual_ne_zero_truncated_viscosity`), which are not shown to have the properties of
Theorem 1.1. -/
theorem exists_residual_ne_zero_of_residual_curlLowerAt {ν : ℝ} (hν : 0 < ν)
    {u : VelocityField} {p : PressureField}
    (hp : ∀ t ∈ Ioo (0 : ℝ) 1, ContDiff ℝ 2 fun y : ℝ^3 ↦ p (t, y)) {C : ℝ} {n₁ : ℕ}
    (h : ∀ n : ℕ, n₁ ≤ n → CurlLowerAt ν (fun y ↦
      NavierStokesR3.ProblemStatement.navierStokesResidual ν u p y.1 y.2) C n)
    {q : PressureField} {r : ℝ} (hr : 0 < r)
    (hq : ∀ w ∈ NavierStokesR3.Reduction.cylinder ((1 : ℝ), (0 : ℝ^3)) r,
      ContDiffAt ℝ 2 (fun y : ℝ^3 ↦ q (w.1, y)) w.2) :
    ∃ w ∈ NavierStokesR3.Reduction.cylinder ((1 : ℝ), (0 : ℝ^3)) r,
      NavierStokesR3.ProblemStatement.navierStokesResidual ν u q w.1 w.2 ≠ 0 := by
  refine exists_residual_ne_zero_of_residual_curl_ne_zero hp (fun ρ hρ ↦ ?_) hr hq
  -- a point of a band in the cylinder; the curl of the residual is not zero there
  obtain ⟨l, w, hw, hb⟩ := exists_mem_cylinder_of_band
    (P := fun l w ↦ Real.exp (-C * (l : ℝ) ^ 2) ≤ ‖SpatialCurl.spatialCurl (fun y ↦
      NavierStokesR3.ProblemStatement.navierStokesResidual ν u p y.1 y.2) w‖)
    SelectedPrimary.outgoing.data.h_pos SelectedPrimary.outgoing.data.h_lt_half
    (mul_nonneg hν.le (LeadingStressWeights.activeRight_pos SelectedPrimary.nominal).le)
    (CurlLowerAt.frequently hν h) hρ
  exact ⟨w, hw, norm_pos_iff.1 ((Real.exp_pos _).trans_le hb)⟩

/-- **Lower bounds for the curl of the residual in the bands exclude an unforced local
singularity.** Let `ν > 0`, let `p` be a pressure whose spatial slices at the times `0 < t < 1`
are `C²`, and let `CurlLowerAt ν` hold for the Navier–Stokes residual of `(u, p)` at viscosity
`ν` in every band `n ≥ n₁`. Then for every pressure `q` and every radius `r`, `u` with the
pressure `q` is not an unforced local singularity at viscosity `ν` on the backward parabolic
cylinder of radius `r` below the point `(1, 0)` (`NavierStokesR3.Reduction.LocalSingularity`).
This is the corollary of `exists_residual_ne_zero_of_residual_curlLowerAt` for the three clauses
of the definition that `not_localSingularity_of_exists_residual_ne_zero` names: a radius
`r > 0`, a pressure that is smooth on the cylinder, and a residual that vanishes there. No
property of Theorem 1.1 is asked: no force, no equation for `(u, p)` and no regularity of `u`.
The lower bounds are a hypothesis. On paper, for flows with the two structural properties of
Constantin, Ignatova and Vicol, the conclusion is the contrapositive of Corollary 3 of Giménez
(doi:10.5281/zenodo.23021281) and of Theorem 1 of Ingimarson, Kukavica and Xu
(arXiv:2610.25531); here it follows from the lower bounds and uses neither.

Why it matters: it is the form of the exclusion for a velocity that is not shown to be a flow
of Theorem 1.1; `not_localSingularity_of_curlLowerAt` is its case for such a flow. -/
theorem not_localSingularity_of_residual_curlLowerAt {ν : ℝ} (hν : 0 < ν) {u : VelocityField}
    {p : PressureField} (hp : ∀ t ∈ Ioo (0 : ℝ) 1, ContDiff ℝ 2 fun y : ℝ^3 ↦ p (t, y))
    {C : ℝ} {n₁ : ℕ} (h : ∀ n : ℕ, n₁ ≤ n → CurlLowerAt ν (fun y ↦
      NavierStokesR3.ProblemStatement.navierStokesResidual ν u p y.1 y.2) C n)
    (q : PressureField) (r : ℝ) :
    ¬ NavierStokesR3.Reduction.LocalSingularity ν u q ((1 : ℝ), (0 : ℝ^3)) r :=
  not_localSingularity_of_exists_residual_ne_zero fun hr hq ↦
    exists_residual_ne_zero_of_residual_curlLowerAt hν hp h hr hq

/-- **Lower bounds for the curl of the force in the bands exclude an unforced local
singularity.** Let `(u, p, f)` have the properties of Theorem 1.1 at a viscosity `ν > 0`, and
let `CurlLowerAt ν f C n` hold for every band `n ≥ n₁`. Then for every pressure `q` and every
radius `r`, `u` with the pressure `q` is not an unforced local singularity at viscosity `ν` on
the backward parabolic cylinder of radius `r` below the singular point `(1, 0)`
(`NavierStokesR3.Reduction.LocalSingularity`). This is
`not_localSingularity_of_residual_curlLowerAt` for the residual of `(u, p)`, which has the
spatial curl of `f` at the times `0 < t < 1` (`spatialCurl_residual_of_candidate`). One force
with the lower bounds is enough, and the pressure `q` need not be `p`. The lower bounds are a
hypothesis here; `exists_not_gevreyAt_of_gaps` has them for the named velocity of a schedule
with gaps. On paper, for flows with the two structural properties of Constantin, Ignatova and
Vicol, the conclusion is the contrapositive of Corollary 3 of Giménez
(doi:10.5281/zenodo.23021281) and of Theorem 1 of Ingimarson, Kukavica and Xu
(arXiv:2610.25531); here it follows from the lower bounds and uses neither.

Why it matters: lower bounds for the curl of one force in the bands show that the force of the
flow cannot be removed near the singular point by any choice of the pressure.
Proof idea: before the singular time the residual of `(u, p)` has the curl of `f`, so the
bounds hold for this residual. The points of the bands enter every backward cylinder below
`(1, 0)`, and a pressure with a vanishing residual on a cylinder would make this curl vanish
there. -/
@[answers force : all]
theorem not_localSingularity_of_curlLowerAt {ν : ℝ} (hν : 0 < ν) {u f : VelocityField}
    {p : PressureField} {K : Set ℝ^3}
    (hc : NavierStokesR3.ProblemStatement.CandidateProperties ν u p f K) {C : ℝ} {n₁ : ℕ}
    (h : ∀ n : ℕ, n₁ ≤ n → CurlLowerAt ν f C n) (q : PressureField) (r : ℝ) :
    ¬ NavierStokesR3.Reduction.LocalSingularity ν u q ((1 : ℝ), (0 : ℝ^3)) r :=
  not_localSingularity_of_residual_curlLowerAt hν
    (fun _ ht ↦ contDiff_slice_of_contDiffOn hc.pressure_smooth ht)
    (fun n hn ↦ (h n hn).congr fun _ ht x ↦ spatialCurl_residual_of_candidate hc ht x) q r

/-! ## Every schedule with gaps, every pressure, at every viscosity for the rescaled velocity -/

/-- A natural number `m ≤ n` is below `2^(n+1)`. -/
private theorem lt_two_pow_succ {m n : ℕ} (h : m ≤ n) : m < 2 ^ (n + 1) :=
  (h.trans_lt Nat.lt_two_pow_self).trans (Nat.pow_lt_pow_right one_lt_two n.lt_succ_self)

/-- **Every schedule with gaps, every pressure, at every viscosity for the rescaled velocity:
the curl of the force, no Gevrey class, no smooth unforced realization below the singular
point, and no unforced local singularity.** Above the geometric threshold there is a constant
`C ≥ 1` such that for every ratio `γ > 2` there are thresholds `N J`, one for each stage, with
the following property. Let `a` be a schedule with `Flow B N0 hN a f` for some force `f`,
`2^(N J) ≤ a_J` and `γ a_J ≤ a_(J+1)` for every stage `J`, and let `ν > 0`. Write `u_ν` for the
rescaled named velocity `scaledVelocity ν (StageWindow.velocity B N0 hN a)`. For EVERY pressure
`p'`, force `f'` and set `K'` such that `u_ν` has the properties of Theorem 1.1 at viscosity `ν`
with `p'`, `f'`, `K'` (the class is large: `CandidateProperties.gauge` gives `p' = p - ψ`,
`f' = f - ∇ψ` for every smooth `ψ` with compact support in positive time):

* `CurlLowerAt ν f' C n` for every band `n` with `3 a₀ < 2^(n+1)`;
* the spatial curl of `f'` is flat at the singular point `(1, 0)`;
* the spatial curl of `f'` is of Gevrey class `s` near `(1, 0)` for no real `s`, and is not
  real-analytic at `(1, 0)`, as a function of `(t, x)`;
* the derivatives of the spatial curl of `f'` grow on every ball around `(1, 0)`: for every
  `A > C` and every `ρ > 0`, `GappedFlow.DerivativeGrowth (curl f') (ν X_b) A ρ`. In words: there
  is an order `m₀` such that for every `m ≥ m₀`, every bound `B` for the derivative of order `m`
  of the curl in `(t, x)` on the ball of radius `ρ` around `(1, 0)` satisfies
  `m! C₀⁻ᵐ exp (κ m² - A / 4) ≤ B`, with `C₀ = √(2 ν X_b + 1) 2^(1/2 - h)` and
  `κ = ((1/2 - h) log 2)² / (4 A)`; `X_b` is the right end of the active annulus and `h` the
  exponent of the profile of the construction. A bound `C Rᵐ (m!)ˢ` of a Gevrey class grows more
  slowly, for every `s`: this is a quantitative form of the preceding clause. The order `m₀` is
  not evaluated;
* hence `f'` is of Gevrey class `s` near `(1, 0)` for no real `s`, and is not real-analytic at
  `(1, 0)`.

And for every radius `r > 0` and EVERY pressure `q` whose spatial slices are `C²` at the points
of the backward parabolic cylinder of radius `r` below `(1, 0)` (in particular every pressure
smooth on it), there is a point of the cylinder where the Navier–Stokes residual at viscosity
`ν` of `u_ν` with the pressure `q` is not zero: with no such pressure does `u_ν` solve the
unforced equations on a backward cylinder below the singular point. For an admissible pressure
`p'` the residual is its force `f'` at the times `0 < t < 1`, which are all the times of the
cylinder when `r ≤ 1`, so no admissible force vanishes on a backward cylinder below the singular
point (not a separate clause; `exists_force_ne_zero_of_gaps` proves it from the first clause).

And for EVERY pressure `q` and every radius `r`, `u_ν` with the pressure `q` is not an unforced
local singularity at viscosity `ν` on the backward parabolic cylinder of radius `r` below
`(1, 0)` (`NavierStokesR3.Reduction.LocalSingularity`: a radius `r > 0` and fields that are
smooth and divergence free on the cylinder and solve the equations without force there, with
bounded energy in the ball and unbounded speed below the point). This last clause is a
consequence of the preceding one (`not_localSingularity_of_exists_residual_ne_zero`): of the
definition it uses three clauses only, a radius `r > 0`, a pressure that is smooth on the
cylinder and a residual that vanishes there.

The clauses on the residual and on local singularities are part of this theorem, so all clauses
hold with the same constant `C` and the same thresholds. They follow from the lower bounds for
the force of the rescaled fields of the construction, whose curl at the times `0 < t < 1` is the
curl of the residual of `u_ν` with the rescaled pressure of the construction
(`exists_residual_ne_zero_of_residual_curlLowerAt`, `not_localSingularity_of_curlLowerAt`). The
clauses on Gevrey classes and analyticity follow from the first two
(`not_gevreyAt_of_curl_band_lower`). So does the growth of the derivatives
(`CurlLowerAt.derivativeGrowth`); it uses the lower bound in every band from some band on, and
the smoothness of `f'`. The constant and the thresholds are chosen before `ν` (the proof takes
them from `exists_curl_ge_of_gaps`, at viscosity one), so one schedule serves every viscosity.
The statement at a viscosity `ν` is about the velocity rescaled to `ν`, not about one velocity
at every viscosity. No power of `ν` multiplies the lower bound: the spatial curl of the rescaled
force is the spatial curl of the force of viscosity one at the dilated point
(`spatialCurl_scaledVelocity`).

The velocity is named; the pressure and the force are arbitrary. Unrestricted claims about the
values or the regularity of the force can depend on its extension after time one or on a
pressure gradient (the properties of Theorem 1.1 do not prescribe the force after time one, and
a change of the pressure changes the force by a gradient). Neither change can create or remove
the lower bound for the spatial curl at times before one that is proved here: the point of
`CurlLowerAt` has `0 < t < 1`, where the curl of the force is the curl of the residual of the
velocity for every pressure (`spatialCurl_eq_of_candidate`). Without the name of the velocity
the bound for the curl would still be weak, because the velocity itself could be changed. The
gap hypotheses (the ratio `γ > 2` and the thresholds) have not been established for the schedule
selected by `NavierStokesR3.breakdown`, so nothing is proved for its fields.

On paper, for flows with the two structural properties of Constantin, Ignatova and Vicol
(arXiv:2609.20803), the clause on the analyticity of the force is their Theorem 1.1, by
contraposition, and the clause on local singularities is the contrapositive of Corollary 3 of
Giménez (doi:10.5281/zenodo.23021281) and of Theorem 1 of Ingimarson, Kukavica and Xu
(arXiv:2610.25531). Here both are corollaries of the lower bound and use neither paper nor
those properties. The lower bound, the clauses on Gevrey classes and the growth of the
derivatives of the curl are what this folder adds.
`NavierStokesR3.QuantitativeProperties.force_derivative_ge` has the growth for the force itself,
with the pressure of the construction; here it is for the curl, for every pressure.

Why it matters: for these velocities the force cannot be removed near the singular point, and
it is not real-analytic or of a Gevrey class there, whatever the pressure. The statement is
about the velocity, at every positive viscosity for the rescaled velocity.
Proof idea: the lower bound for the force of the construction at viscosity one
(`exists_curl_ge_of_gaps`) is carried to the viscosity `ν` by the rescaling and to another
pressure by the equality of the curls before the singular time. A flat curl with these lower
bounds is of no Gevrey class, and the points of the bands enter every backward cylinder. -/
@[answers force analytic : family]
theorem exists_not_gevreyAt_of_gaps (B N0 : ℕ)
    (hN : SelectedCarrierGeometry.geometricThreshold ≤ N0) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ γ : ℝ, 2 < γ → ∃ N : ℕ → ℕ, ∀ (a : ℕ → ℕ) (f : VelocityField),
      Flow B N0 hN a f → (∀ J, 2 ^ N J ≤ a J) → (∀ J, γ * (a J : ℝ) ≤ a (J + 1)) →
      ∀ ν : ℝ, 0 < ν →
        (∀ (p' : PressureField) (f' : VelocityField) (K' : Set ℝ^3),
          NavierStokesR3.ProblemStatement.CandidateProperties ν
            (scaledVelocity ν (StageWindow.velocity B N0 hN a)) p' f' K' →
          (∀ n : ℕ, 3 * a 0 < 2 ^ (n + 1) → CurlLowerAt ν f' C n) ∧
          FlatAt (SpatialCurl.spatialCurl f') ((1 : ℝ), (0 : ℝ^3)) ∧
          (∀ s : ℝ, ¬ GevreyAt s (SpatialCurl.spatialCurl f') ((1 : ℝ), (0 : ℝ^3))) ∧
          ¬ AnalyticAt ℝ (SpatialCurl.spatialCurl f') ((1 : ℝ), (0 : ℝ^3)) ∧
          (∀ A ρ : ℝ, C < A → 0 < ρ → GappedFlow.DerivativeGrowth (SpatialCurl.spatialCurl f')
            (ν * NominalConeAssembly.activeRight SelectedPrimary.nominal) A ρ) ∧
          (∀ s : ℝ, ¬ GevreyAt s f' ((1 : ℝ), (0 : ℝ^3))) ∧
          ¬ AnalyticAt ℝ f' ((1 : ℝ), (0 : ℝ^3))) ∧
        (∀ (q : PressureField) (r : ℝ), 0 < r →
          (∀ w ∈ NavierStokesR3.Reduction.cylinder ((1 : ℝ), (0 : ℝ^3)) r,
            ContDiffAt ℝ 2 (fun y : ℝ^3 ↦ q (w.1, y)) w.2) →
          ∃ w ∈ NavierStokesR3.Reduction.cylinder ((1 : ℝ), (0 : ℝ^3)) r,
            NavierStokesR3.ProblemStatement.navierStokesResidual ν
              (scaledVelocity ν (StageWindow.velocity B N0 hN a)) q w.1 w.2 ≠ 0) ∧
        ∀ (q : PressureField) (r : ℝ),
          ¬ NavierStokesR3.Reduction.LocalSingularity ν
            (scaledVelocity ν (StageWindow.velocity B N0 hN a)) q ((1 : ℝ), (0 : ℝ^3)) r := by
  obtain ⟨C, hC, hall⟩ := exists_curl_ge_of_gaps B N0 hN
  refine ⟨C, hC, fun γ hγ ↦ ?_⟩
  obtain ⟨N, hlow⟩ := hall γ hγ
  refine ⟨N, fun a f F hbig hgap ν hν ↦ ?_⟩
  obtain ⟨K, hc⟩ := F.candidate
  -- the fields of the construction, rescaled, with their own pressure and force
  have hcν := NavierStokesR3.ViscosityScaling.candidate_at_viscosity hc hν
  have hflatν : FlatAt (scaledVelocity ν f) ((1 : ℝ), (0 : ℝ^3)) :=
    LateRest.flatAt_rescale hc.force_smooth F.flat _ _
  have hbands : ∀ n : ℕ, 3 * a 0 < 2 ^ (n + 1) → CurlLowerAt ν (scaledVelocity ν f) C n :=
    fun n hn ↦ (hlow a f F hbig hgap n hn).at_viscosity hν
  -- the two clauses on backward cylinders: at the times before one the residual of the rescaled
  -- fields of the construction has the curl of their force
  refine ⟨fun p' f' K' hc' ↦ ?_,
    fun q r hr hq ↦ exists_residual_ne_zero_of_residual_curlLowerAt (n₁ := 3 * a 0) hν
      (fun _ ht ↦ contDiff_slice_of_contDiffOn hcν.pressure_smooth ht)
      (fun n hn ↦ (hbands n (lt_two_pow_succ hn)).congr
        fun _ ht x ↦ spatialCurl_residual_of_candidate hcν ht x) hr hq,
    not_localSingularity_of_curlLowerAt (n₁ := 3 * a 0) hν hcν
      fun n hn ↦ hbands n (lt_two_pow_succ hn)⟩
  -- another pressure: the curl of the force is the same before the singular time
  obtain ⟨heq, hflat'⟩ := curl_force_gauge hcν hc' hflatν
  have hbands' : ∀ n : ℕ, 3 * a 0 < 2 ^ (n + 1) → CurlLowerAt ν f' C n :=
    fun n hn ↦ (hbands n hn).congr heq
  have hseq : ∀ n : ℕ, 3 * a 0 ≤ n → CurlLowerAt ν f' C n :=
    fun n hn ↦ hbands' n (lt_two_pow_succ hn)
  obtain ⟨hG, hA, hG', hA'⟩ := not_gevreyAt_of_curl_band_lower
    SelectedPrimary.outgoing.data.h_pos SelectedPrimary.outgoing.data.h_lt_half hflat'
    (mul_nonneg hν.le (LeadingStressWeights.activeRight_pos SelectedPrimary.nominal).le)
    (CurlLowerAt.frequently hν hseq)
  exact ⟨hbands', hflat', hG, hA, fun A ρ hCA hρ ↦ CurlLowerAt.derivativeGrowth hν hflat' hseq
    ((zero_lt_one.trans_le hC).trans hCA) hCA hρ
    (contDiff_spatialCurl hc'.force_smooth).contDiffOn, hG', hA'⟩

/-- **Viscosity one.** The case `ν = 1` of `exists_not_gevreyAt_of_gaps`, stated for the velocity
`StageWindow.velocity B N0 hN a` itself: the rescaling to viscosity one is the identity
(`scaledVelocity_one`). Above the geometric threshold there is a constant `C ≥ 1` such that for
every ratio `γ > 2` there are thresholds `N J` with: for every schedule `a` with
`Flow B N0 hN a f` for some force `f`, `2^(N J) ≤ a_J` and `γ a_J ≤ a_(J+1)`, and for EVERY
pressure `p'`, force `f'` and set `K'` that give this velocity the properties of Theorem 1.1 at
viscosity one, `CurlLowerAt 1 f' C n` holds in every band `n` with `3 a₀ < 2^(n+1)`, the spatial
curl of `f'` is flat at `(1, 0)`, the spatial curl of `f'` is of no Gevrey class near `(1, 0)`
and is not real-analytic there, its derivatives grow on every ball around `(1, 0)`
(`GappedFlow.DerivativeGrowth (curl f') X_b A ρ` for every `A > C` and every `ρ > 0`), and hence
`f'` is of no Gevrey class near `(1, 0)` and is not real-analytic there; for every radius
`r > 0` and EVERY pressure `q` whose spatial slices are `C²` at the points of the backward
parabolic cylinder of radius `r` below `(1, 0)`, the Navier–Stokes residual at viscosity one of
this velocity with the pressure `q` is not zero at some point of the cylinder; and hence, for
EVERY pressure `q` and every radius `r`, this velocity with the pressure `q` is not an unforced
local singularity at viscosity one on the backward parabolic cylinder of radius `r` below
`(1, 0)`. The velocity is named, the pressure and the force are arbitrary, and the schedule
satisfies the stated gap hypotheses; see `exists_not_gevreyAt_of_gaps` for what the clauses on
the force do and do not depend on, for the growth of the derivatives in words, and for what is
known on paper.

Why it matters: at viscosity one the statement is about the velocity of the construction
itself and reads without the rescaling.
Proof idea: `exists_not_gevreyAt_of_gaps` at `ν = 1`, where the rescaling is the identity
(`scaledVelocity_one`). -/
@[answers force analytic : family]
theorem exists_not_gevreyAt_of_gaps_one (B N0 : ℕ)
    (hN : SelectedCarrierGeometry.geometricThreshold ≤ N0) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ γ : ℝ, 2 < γ → ∃ N : ℕ → ℕ, ∀ (a : ℕ → ℕ) (f : VelocityField),
      Flow B N0 hN a f → (∀ J, 2 ^ N J ≤ a J) → (∀ J, γ * (a J : ℝ) ≤ a (J + 1)) →
      (∀ (p' : PressureField) (f' : VelocityField) (K' : Set ℝ^3),
        NavierStokesR3.ProblemStatement.CandidateProperties 1
          (StageWindow.velocity B N0 hN a) p' f' K' →
        (∀ n : ℕ, 3 * a 0 < 2 ^ (n + 1) → CurlLowerAt 1 f' C n) ∧
        FlatAt (SpatialCurl.spatialCurl f') ((1 : ℝ), (0 : ℝ^3)) ∧
        (∀ s : ℝ, ¬ GevreyAt s (SpatialCurl.spatialCurl f') ((1 : ℝ), (0 : ℝ^3))) ∧
        ¬ AnalyticAt ℝ (SpatialCurl.spatialCurl f') ((1 : ℝ), (0 : ℝ^3)) ∧
        (∀ A ρ : ℝ, C < A → 0 < ρ → GappedFlow.DerivativeGrowth (SpatialCurl.spatialCurl f')
          (NominalConeAssembly.activeRight SelectedPrimary.nominal) A ρ) ∧
        (∀ s : ℝ, ¬ GevreyAt s f' ((1 : ℝ), (0 : ℝ^3))) ∧
        ¬ AnalyticAt ℝ f' ((1 : ℝ), (0 : ℝ^3))) ∧
      (∀ (q : PressureField) (r : ℝ), 0 < r →
        (∀ w ∈ NavierStokesR3.Reduction.cylinder ((1 : ℝ), (0 : ℝ^3)) r,
          ContDiffAt ℝ 2 (fun y : ℝ^3 ↦ q (w.1, y)) w.2) →
        ∃ w ∈ NavierStokesR3.Reduction.cylinder ((1 : ℝ), (0 : ℝ^3)) r,
          NavierStokesR3.ProblemStatement.navierStokesResidual 1
            (StageWindow.velocity B N0 hN a) q w.1 w.2 ≠ 0) ∧
      ∀ (q : PressureField) (r : ℝ),
        ¬ NavierStokesR3.Reduction.LocalSingularity 1
          (StageWindow.velocity B N0 hN a) q ((1 : ℝ), (0 : ℝ^3)) r := by
  obtain ⟨C, hC, hall⟩ := exists_not_gevreyAt_of_gaps B N0 hN
  refine ⟨C, hC, fun γ hγ ↦ (hall γ hγ).imp fun N h a f F hbig hgap ↦ ?_⟩
  have h1 := h a f F hbig hgap 1 one_pos
  rwa [scaledVelocity_one, one_mul] at h1

/-- **One schedule for every pressure, at every viscosity for the rescaled named velocity.**
Above the geometric threshold there is a constant `C ≥ 1` such that for every `lower` and every
gap function `G` there is ONE schedule `a` with `lower ≤ a₀`, `G j (a_j) ≤ a_(j+1)` and
`3 a_j ≤ a_(j+1)` that has all of the following. The fields of `a` have `Flow` with some force
(the properties of Theorem 1.1 at viscosity one). For every viscosity `ν > 0`, with `u_ν` the
rescaled named velocity `scaledVelocity ν (StageWindow.velocity B N0 hN a)`:

* `u_ν` has the properties of Theorem 1.1 at viscosity `ν` with the rescaled pressure of the
  construction, some force and some compact set, so the next clause is not vacuous;
* for EVERY pressure `p'`, force `f'` and set `K'` that give `u_ν` the properties of Theorem 1.1
  at viscosity `ν` (the class is large: `CandidateProperties.gauge` gives `p' = p - ψ`,
  `f' = f - ∇ψ` for every smooth `ψ` with compact support in positive time):
  `CurlLowerAt ν f' C n` in every band `n` with `3 a₀ < 2^(n+1)` (a lower bound for the spatial
  curl of `f'` at a point with `0 < t < 1`), the spatial curl of `f'` is flat at `(1, 0)`, the
  spatial curl of `f'` is of no Gevrey class near `(1, 0)` and is not real-analytic there, its
  derivatives grow on every ball around `(1, 0)`
  (`GappedFlow.DerivativeGrowth (curl f') (ν X_b) A ρ` for every `A > C` and every `ρ > 0`), and
  hence `f'` is of no Gevrey class near `(1, 0)` and is not real-analytic there;
* for every radius `r > 0` and EVERY pressure `q` whose spatial slices are `C²` at the points of
  the backward parabolic cylinder of radius `r` below `(1, 0)` (in particular every pressure
  smooth on it), the Navier–Stokes residual at viscosity `ν` of `u_ν` with the pressure `q` is
  not zero at some point of the cylinder: with no such pressure does `u_ν` solve the unforced
  equations on a backward cylinder below the singular point;
* hence, for EVERY pressure `q` and every radius `r`, `u_ν` with the pressure `q` is not an
  unforced local singularity at viscosity `ν` on the backward parabolic cylinder of radius `r`
  below `(1, 0)`.

One schedule has all the clauses, at every viscosity, and `C` does not depend on `ν`, `lower` or
`G`; the schedule and `C` are not evaluated. The schedule is supplied by
`GappedFlow.exists_flow_of_gaps` for the thresholds of `exists_not_gevreyAt_of_gaps` at the
ratio `3`; no comparison with the schedule selected by `NavierStokesR3.breakdown` is proved.
The velocity is the named velocity of that schedule, rescaled, and the pressure and the force
are arbitrary; see `exists_not_gevreyAt_of_gaps` for the statement for every schedule with the
gap hypotheses, for what the clauses on the force do and do not depend on, and for what is
known on paper.

Why it matters: the hypotheses of `exists_not_gevreyAt_of_gaps` hold for some schedule, with
`a₀` and the gaps as large as wished. So there are flows with the properties of Theorem 1.1,
at every positive viscosity, whose force cannot be removed near the singular point and is of
no Gevrey class there, for every pressure.
Proof idea: `GappedFlow.exists_flow_of_gaps` gives a schedule above the thresholds of
`exists_not_gevreyAt_of_gaps` at the ratio `3`; that theorem is applied to it. -/
@[answers force analytic : construction]
theorem exists_flow_curl (B N0 : ℕ) (hN : SelectedCarrierGeometry.geometricThreshold ≤ N0) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (lower : ℕ) (G : ℕ → ℕ → ℕ), ∃ a : ℕ → ℕ,
      lower ≤ a 0 ∧ (∀ j, G j (a j) ≤ a (j + 1)) ∧ (∀ j, 3 * a j ≤ a (j + 1)) ∧
      (∃ f : VelocityField, Flow B N0 hN a f) ∧
      ∀ ν : ℝ, 0 < ν →
        (∃ (f : VelocityField) (K : Set ℝ^3),
          NavierStokesR3.ProblemStatement.CandidateProperties ν
            (scaledVelocity ν (StageWindow.velocity B N0 hN a))
            (scaledPressure ν (StageWindow.pressure B N0 hN a)) f K) ∧
        (∀ (p' : PressureField) (f' : VelocityField) (K' : Set ℝ^3),
          NavierStokesR3.ProblemStatement.CandidateProperties ν
            (scaledVelocity ν (StageWindow.velocity B N0 hN a)) p' f' K' →
          (∀ n : ℕ, 3 * a 0 < 2 ^ (n + 1) → CurlLowerAt ν f' C n) ∧
          FlatAt (SpatialCurl.spatialCurl f') ((1 : ℝ), (0 : ℝ^3)) ∧
          (∀ s : ℝ, ¬ GevreyAt s (SpatialCurl.spatialCurl f') ((1 : ℝ), (0 : ℝ^3))) ∧
          ¬ AnalyticAt ℝ (SpatialCurl.spatialCurl f') ((1 : ℝ), (0 : ℝ^3)) ∧
          (∀ A ρ : ℝ, C < A → 0 < ρ → GappedFlow.DerivativeGrowth (SpatialCurl.spatialCurl f')
            (ν * NominalConeAssembly.activeRight SelectedPrimary.nominal) A ρ) ∧
          (∀ s : ℝ, ¬ GevreyAt s f' ((1 : ℝ), (0 : ℝ^3))) ∧
          ¬ AnalyticAt ℝ f' ((1 : ℝ), (0 : ℝ^3))) ∧
        (∀ (q : PressureField) (r : ℝ), 0 < r →
          (∀ w ∈ NavierStokesR3.Reduction.cylinder ((1 : ℝ), (0 : ℝ^3)) r,
            ContDiffAt ℝ 2 (fun y : ℝ^3 ↦ q (w.1, y)) w.2) →
          ∃ w ∈ NavierStokesR3.Reduction.cylinder ((1 : ℝ), (0 : ℝ^3)) r,
            NavierStokesR3.ProblemStatement.navierStokesResidual ν
              (scaledVelocity ν (StageWindow.velocity B N0 hN a)) q w.1 w.2 ≠ 0) ∧
        ∀ (q : PressureField) (r : ℝ),
          ¬ NavierStokesR3.Reduction.LocalSingularity ν
            (scaledVelocity ν (StageWindow.velocity B N0 hN a)) q ((1 : ℝ), (0 : ℝ^3)) r := by
  obtain ⟨C, hC, hall⟩ := exists_not_gevreyAt_of_gaps B N0 hN
  obtain ⟨N, hgev⟩ := hall 3 (by norm_num)
  refine ⟨C, hC, fun lower G ↦ ?_⟩
  obtain ⟨a, hlower, hG, hbig, hgap, f, F⟩ := GappedFlow.exists_flow_of_gaps B N0 hN 3 N lower G
  obtain ⟨K, hc⟩ := F.candidate
  exact ⟨a, hlower, hG, fun j ↦ by exact_mod_cast hgap j, ⟨f, F⟩, fun ν hν ↦
    ⟨⟨_, _, NavierStokesR3.ViscosityScaling.candidate_at_viscosity hc hν⟩,
      hgev a f F hbig hgap ν hν⟩⟩

open SelectedCandidateConstruction in
/-- **The stages of the proof of Theorem 1.1: one schedule with the quantitative properties and
the statements on the curl.** For the budget and the threshold of the construction behind
Theorem 1.1, `B = selectedBudget` and `N0 = selectedThreshold`, there are constants `C ≥ 1` and
`C' ≥ 1` such that for every `lower` and every gap function `G` there is ONE schedule `a` with
`lower ≤ a₀`, `G j (a_j) ≤ a_(j+1)` and `3 a_j ≤ a_(j+1)` whose fields have `Flow` with some force
and which has all of the following for every viscosity `ν > 0`. Write
`u_ν = NavierStokesR3.scheduleVelocity ν a` and `p_ν = NavierStokesR3.schedulePressure ν a` for
the fields of these stages, summed with `a` and rescaled to the viscosity `ν`.

* Some force and some compact set give `(u_ν, p_ν)` the properties of Theorem 1.1 at viscosity
  `ν`.
* The conclusions of `NavierStokesR3.breakdown_quantitative`, with the constant `C'`: every
  force that gives `(u_ν, p_ν)` these properties, with any compact set, has no global smooth
  solution of bounded energy from rest and has `QuantitativeProperties ν a₀ C'`.
* The conclusions of `exists_flow_curl`, with the constant `C`: for EVERY pressure `p'`, force
  `f'` and set `K'` that give `u_ν` the properties of Theorem 1.1 at viscosity `ν`,
  `CurlLowerAt ν f' C n` in every band `n` with `3 a₀ < 2^(n+1)`, the spatial curl of `f'` is
  flat at `(1, 0)`, the spatial curl of `f'` is of no Gevrey class near `(1, 0)` and is not
  real-analytic there, its derivatives grow on every ball around `(1, 0)`
  (`GappedFlow.DerivativeGrowth (curl f') (ν X_b) A ρ` for every `A > C` and every `ρ > 0`), and
  hence `f'` is of no Gevrey class near `(1, 0)` and is not real-analytic there; for every
  radius `r > 0` and EVERY pressure `q` whose spatial slices are `C²` at the points of the
  backward parabolic cylinder of radius `r` below `(1, 0)`, the Navier–Stokes residual at
  viscosity `ν` of `u_ν` with the pressure `q` is not zero at some point of the cylinder; and
  hence, for EVERY pressure `q` and every radius `r`, `u_ν` with the pressure `q` is not an
  unforced local singularity at viscosity `ν` on the backward parabolic cylinder of radius `r`
  below `(1, 0)`.

`breakdown_quantitative` and `exists_flow_curl` each assert a schedule of their own, from two
existence statements with different stage thresholds. Here the schedule is supplied by
`GappedFlow.exists_flow_of_gaps` for the larger of the two thresholds of each stage, at the
ratio `3`, so one schedule has both lists of properties; it is not claimed to be the schedule
that either of those theorems asserts. The second clause is for the pressure of the
construction; in the third the pressure is arbitrary. The stages are those of the proof of
Theorem 1.1; the schedule satisfies gap hypotheses that have not been established for the
schedule selected by that proof. The constants and the schedule are not evaluated.

Why it matters: for the stages of the proof of Theorem 1.1, one schedule gives at every
viscosity a flow that has both the earlier quantitative properties, for the pressure of the
construction, and the statements on the curl, for every pressure.
Proof idea: take a schedule above the thresholds of `exists_not_gevreyAt_of_gaps` and of
`GappedFlow.exists_oscillation_of_gaps` at the ratio `3` (`GappedFlow.exists_flow_of_gaps`),
and apply both theorems to it. -/
@[answers force analytic : construction]
theorem selected_exists_flow_curl :
    ∃ C C' : ℝ, 1 ≤ C ∧ 1 ≤ C' ∧ ∀ (lower : ℕ) (G : ℕ → ℕ → ℕ), ∃ a : ℕ → ℕ,
      lower ≤ a 0 ∧ (∀ j, G j (a j) ≤ a (j + 1)) ∧ (∀ j, 3 * a j ≤ a (j + 1)) ∧
      (∃ f : VelocityField,
        Flow selectedBudget selectedThreshold selectedThreshold_geometry a f) ∧
      ∀ ν : ℝ, 0 < ν →
        (∃ (f : VelocityField) (K : Set ℝ^3),
          NavierStokesR3.ProblemStatement.CandidateProperties ν
            (NavierStokesR3.scheduleVelocity ν a) (NavierStokesR3.schedulePressure ν a) f K) ∧
        (∀ (f : VelocityField) (K : Set ℝ^3),
          NavierStokesR3.ProblemStatement.CandidateProperties ν
            (NavierStokesR3.scheduleVelocity ν a) (NavierStokesR3.schedulePressure ν a) f K →
          ¬ Nonempty (NavierStokesR3.ProblemStatement.GlobalFiniteEnergySolution ν f) ∧
          NavierStokesR3.QuantitativeProperties ν (a 0) C'
            (NavierStokesR3.scheduleVelocity ν a) (NavierStokesR3.schedulePressure ν a) f) ∧
        (∀ (p' : PressureField) (f' : VelocityField) (K' : Set ℝ^3),
          NavierStokesR3.ProblemStatement.CandidateProperties ν
            (NavierStokesR3.scheduleVelocity ν a) p' f' K' →
          (∀ n : ℕ, 3 * a 0 < 2 ^ (n + 1) → CurlLowerAt ν f' C n) ∧
          FlatAt (SpatialCurl.spatialCurl f') ((1 : ℝ), (0 : ℝ^3)) ∧
          (∀ s : ℝ, ¬ GevreyAt s (SpatialCurl.spatialCurl f') ((1 : ℝ), (0 : ℝ^3))) ∧
          ¬ AnalyticAt ℝ (SpatialCurl.spatialCurl f') ((1 : ℝ), (0 : ℝ^3)) ∧
          (∀ A ρ : ℝ, C < A → 0 < ρ → GappedFlow.DerivativeGrowth (SpatialCurl.spatialCurl f')
            (ν * NominalConeAssembly.activeRight SelectedPrimary.nominal) A ρ) ∧
          (∀ s : ℝ, ¬ GevreyAt s f' ((1 : ℝ), (0 : ℝ^3))) ∧
          ¬ AnalyticAt ℝ f' ((1 : ℝ), (0 : ℝ^3))) ∧
        (∀ (q : PressureField) (r : ℝ), 0 < r →
          (∀ w ∈ NavierStokesR3.Reduction.cylinder ((1 : ℝ), (0 : ℝ^3)) r,
            ContDiffAt ℝ 2 (fun y : ℝ^3 ↦ q (w.1, y)) w.2) →
          ∃ w ∈ NavierStokesR3.Reduction.cylinder ((1 : ℝ), (0 : ℝ^3)) r,
            NavierStokesR3.ProblemStatement.navierStokesResidual ν
              (NavierStokesR3.scheduleVelocity ν a) q w.1 w.2 ≠ 0) ∧
        ∀ (q : PressureField) (r : ℝ),
          ¬ NavierStokesR3.Reduction.LocalSingularity ν
            (NavierStokesR3.scheduleVelocity ν a) q ((1 : ℝ), (0 : ℝ^3)) r := by
  obtain ⟨C, hC, hall⟩ :=
    exists_not_gevreyAt_of_gaps selectedBudget selectedThreshold selectedThreshold_geometry
  obtain ⟨N, hcurl⟩ := hall 3 (by norm_num)
  obtain ⟨C', hC', hall'⟩ := GappedFlow.exists_oscillation_of_gaps selectedBudget
    selectedThreshold selectedThreshold_geometry
  obtain ⟨N', hosc⟩ := hall' 3 (by norm_num)
  refine ⟨C, C', hC, hC', fun lower G ↦ ?_⟩
  -- one schedule above the thresholds of both statements
  obtain ⟨a, hlower, hG, hbig, hgap, f, F⟩ := GappedFlow.exists_flow_of_gaps selectedBudget
    selectedThreshold selectedThreshold_geometry 3 (fun J ↦ max (N J) (N' J)) lower G
  have hbigN : ∀ J, 2 ^ N J ≤ a J := fun J ↦
    (Nat.pow_le_pow_right two_pos (le_max_left _ _)).trans (hbig J)
  have hbigN' : ∀ J, 2 ^ N' J ≤ a J := fun J ↦
    (Nat.pow_le_pow_right two_pos (le_max_right _ _)).trans (hbig J)
  obtain ⟨K, hc⟩ := F.candidate
  refine ⟨a, hlower, hG, fun j ↦ by exact_mod_cast hgap j, ⟨f, F⟩, fun ν hν ↦ ?_⟩
  have hcν := NavierStokesR3.ViscosityScaling.candidate_at_viscosity hc hν
  have hqν := (NavierStokesR3.QuantitativeProperties.of_flow F
    (hosc a f F hbigN' hgap)).at_viscosity hc.force_smooth hν
  exact ⟨⟨_, _, hcν⟩, fun f₁ K₁ hc₁ ↦ ⟨hc₁.no_global_solution hν, hqν.of_candidate hcν hc₁⟩,
    hcurl a f F hbigN hgap ν hν⟩

end NavierStokes.ForceCurl
