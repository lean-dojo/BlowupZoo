/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
import NavierStokes.Relax.Reduction
import NavierStokes.Robustness.AxisCurl
import NavierStokes.Robustness.ForceGevrey
import Questions.NavierStokes

/-!
# The curl of the force does not depend on the pressure

## Motivation

Question `force` (Hou's second question; thought experiment `no-force`): can another pressure
remove the force of the blowup near the singular point? Another pressure changes the force by a
gradient, so the answer lies in the part of the force that no gradient changes: its curl in
space. The module also serves question `analytic` (Hou's third question; thought experiment
`analytic-force`): it has the criterion by which a lower bound for the curl excludes every
Gevrey class and analyticity of the force, for every pressure. These are general lemmas: the
construction is not used, and the lower bounds are hypotheses here.
`NavierStokes.ForceCurl.Force` and `NavierStokes.ForceCurl.Truncated` prove the lower bounds
for the fields of the construction, and `NavierStokes.ForceCurl.Viscosity` combines them with
this module.

## The idea

A force that gives a velocity and a pressure the properties of Theorem 1.1 is, at the times
`0 < t < 1`, the Navier–Stokes residual of the velocity and the pressure. With another pressure
the residual changes by the gradient of the difference of the pressures. The curl of a gradient
is zero, because second derivatives are symmetric. So at these times the curl in space of the
force is the same for every pressure: the velocity fixes it. Three things follow.

* A lower bound for the curl before the singular time and the flatness of the curl at the
  singular point `(1, 0)` hold for the force of every pressure once they hold for the force of
  one. For the flatness, the two curls are smooth and agree at the times `0 < t < 1`, whose
  closure contains `(1, 0)`.
* If a pressure made the velocity solve the equations without force on a backward cylinder
  below the singular point, the curl of the residual with every other pressure would vanish
  there. So points with nonzero curl in every such cylinder exclude an unforced local
  singularity, for every pressure.
* The spatial curl of a field is a fixed linear map applied to its derivative. So Gevrey bounds
  and analyticity pass from a field to its curl, and flatness does for a smooth field. A curl
  that is flat at `(1, 0)` and at least `exp (-K l²)` at points of infinitely many bands `l` is
  of no Gevrey class near `(1, 0)`, and then the field is of none.

The two facts on the pressure are proved first for the residual of a velocity with two
pressures, with no property of Theorem 1.1 (`spatialCurl_residual_congr`,
`exists_residual_ne_zero_of_residual_curl_ne_zero`). The statements for forces and for local
singularities are their corollaries.

## Main results

* **general lemma** `NavierStokes.ForceCurl.spatialCurl_residual_congr`: for every velocity `u`,
  every real `ν` and two pressures `p`, `q` whose spatial slices at the time `t` are `C²` at `x`,
  the Navier–Stokes residuals of `(u, q)` and `(u, p)` at viscosity `ν` have the same spatial curl
  at `(t, x)`. No property of Theorem 1.1 and no regularity of `u` are asked.
* **all** `NavierStokes.ForceCurl.spatialCurl_eq_of_candidate`: for every velocity and two
  pressures, forces and compact sets that give it the properties of Theorem 1.1 at one
  viscosity (every real `ν`), the two forces have the same spatial curl at every `(t, x)` with
  `0 < t < 1`.
* **all** `NavierStokes.ForceCurl.flatAt_spatialCurl_congr_of_candidate`,
  `NavierStokes.ForceCurl.flatAt_spatialCurl_of_candidate`: for two such forces `f`, `f'`, if
  the spatial curl of `f` is flat at `(1, 0)`, and in particular if `f` is flat at `(1, 0)`,
  then the spatial curl of `f'` is flat at `(1, 0)`.
* **all** `NavierStokes.ForceCurl.curl_force_gauge`: for `f` flat at `(1, 0)`, the equality of
  the curls and the flatness of the curl of `f'` together; a bundle of the preceding results,
  not a further one.
* **general lemma** `NavierStokes.ForceCurl.gevreyAt_spatialCurl`,
  `NavierStokes.ForceCurl.analyticAt_spatialCurl`, `NavierStokes.ForceCurl.flatAt_spatialCurl`:
  for every field on space-time `ℝ × ℝ³`, the Gevrey class `s` near a point `z` (every real
  `s`) and real-analyticity at `z` pass to the spatial curl; flatness at `z` passes for a field
  that is smooth at `z`.
* **general lemma** `NavierStokes.ForceCurl.not_gevreyAt_of_curl_band_lower`: let `0 < h < 1/2`,
  `X_b ≥ 0` and `K_c` real, and let the spatial curl of a field `g` be flat at `(1, 0)`. If for
  infinitely many `l` there is a point with `t < 1`, similarity scale `q ≤ 2 · 2⁻ˡ` and
  `r² / 2 ≤ X_b q` at which the spatial curl of `g` has norm at least `exp (-K_c l²)`, then the
  spatial curl of `g` is of Gevrey class `s` near `(1, 0)` for no real `s` and is not
  real-analytic at `(1, 0)`, and the same holds for `g`. No smoothness of `g`, no flatness of
  `g` itself and no equation are asked.
* **general lemma** `NavierStokes.ForceCurl.spatialCurl_pressureGradient`,
  `NavierStokes.ForceCurl.spatialCurl_add_pressureGradient`: the spatial curl of the gradient
  of a pressure whose spatial slice is `C²` at the point vanishes there, and adding such a
  gradient to a field does not change the spatial curl of the field at the point.
* **general lemma** `NavierStokes.ForceCurl.exists_residual_ne_zero_of_residual_curl_ne_zero`: for
  every velocity `u`, every real `ν` and every pressure `p` whose spatial slices at the times
  `0 < t < 1` are `C²`: if every backward parabolic cylinder below `(1, x₀)`
  (`NavierStokesR3.Reduction.cylinder`) has a point where the spatial curl of the residual of
  `(u, p)` is not zero, then for every radius `r > 0` and every pressure `q` whose spatial
  slices are `C²` at the points of the cylinder of radius `r` below `(1, x₀)` (in particular
  every pressure that is smooth on that cylinder), the residual of `(u, q)` is not zero at some
  point of that cylinder. No property of Theorem 1.1 is asked.
* **all** `NavierStokes.ForceCurl.not_localSingularity_of_exists_residual_ne_zero`: an unforced
  local singularity (`NavierStokesR3.Reduction.LocalSingularity`) has a radius `r > 0`, a
  pressure that is smooth on the cylinder and a residual that vanishes there; a velocity and a
  pressure whose residual does not vanish on the cylinder under the first two are not one. Only
  these three clauses of the definition are used.
* **all** `NavierStokes.ForceCurl.not_localSingularity_of_residual_curl_ne_zero`: for every
  velocity `u`, every real `ν` and every pressure `p` whose spatial slices at the times
  `0 < t < 1` are `C²`: if every backward parabolic cylinder below `(1, x₀)` has a point where
  the spatial curl of the residual of `(u, p)` is not zero, then `u` with any pressure is not
  an unforced local singularity at `(1, x₀)`, on the cylinder of any radius.
* **all** `NavierStokes.ForceCurl.not_localSingularity_of_curl_ne_zero`: for fields `(u, p, f)`
  with the properties of Theorem 1.1 at a viscosity `ν`: if every cylinder below `(1, x₀)` has
  a point where the spatial curl of `f` is not zero, then `u` with any pressure is not an
  unforced local singularity at `(1, x₀)`, on the cylinder of any radius.
* **general lemma** `NavierStokes.ForceCurl.exists_mem_cylinder_of_band`: for `0 < h < 1/2` and
  `X_b ≥ 0`, points with `t < 1`, similarity scale `q ≤ 2 · 2⁻ˡ` and `r² / 2 ≤ X_b q` for
  infinitely many `l`, with any property, enter every backward parabolic cylinder below
  `(1, 0)`.

## Relations

* Used here: the criterion for a flat function that is bounded below at points tending to the
  point, in the form for the bands, `NavierStokes.ForceGevrey.not_gevreyAt_of_band_lower` and
  `NavierStokes.ForceGevrey.not_analyticAt_of_band_ne_zero`. `not_gevreyAt_of_curl_band_lower`
  is these two statements for the spatial curl, followed by the transfer from a field to its
  curl. Also `NavierStokes.FlatAt`, `NavierStokes.GevreyAt`, `NavierStokes.GevreyBound` and
  `NavierStokes.flatAt_of_mem_closure` (`NavierStokes.Robustness.Gevrey`), and the cylinders
  and the definition `NavierStokesR3.Reduction.LocalSingularity`
  (`NavierStokes.Relax.Reduction`).
* Corollaries inside the module: `spatialCurl_eq_of_candidate` of `spatialCurl_residual_congr`;
  `flatAt_spatialCurl_of_candidate` of `flatAt_spatialCurl_congr_of_candidate`;
  `not_localSingularity_of_residual_curl_ne_zero` of
  `exists_residual_ne_zero_of_residual_curl_ne_zero` and
  `not_localSingularity_of_exists_residual_ne_zero`; `not_localSingularity_of_curl_ne_zero` of
  `not_localSingularity_of_residual_curl_ne_zero`.
* `NavierStokesR3.AxisCurl.curlZ_pressureGradient` is the third component of
  `spatialCurl_pressureGradient`.
* Generalized later: `NavierStokes.AnalyticForce.IsForce.spatialCurl_eq` and
  `NavierStokes.AnalyticForce.IsForce.flatAt_spatialCurl` have the conclusions of
  `spatialCurl_eq_of_candidate` and `flatAt_spatialCurl_congr_of_candidate` for every pressure
  and force of a velocity in the sense of `NavierStokes.AnalyticForce.IsForce`;
  `NavierStokes.AnalyticForce.Relations` proves that the statements here are cases of them.
* Used later: `NavierStokes.ForceCurl.exists_not_gevreyAt_of_gaps` applies `curl_force_gauge`
  and `not_gevreyAt_of_curl_band_lower`;
  `NavierStokes.ForceCurl.exists_residual_ne_zero_of_residual_curlLowerAt` applies
  `exists_residual_ne_zero_of_residual_curl_ne_zero` and `exists_mem_cylinder_of_band`;
  `NavierStokes.ForceCurl.exists_curl_ge_truncated_viscosity` applies
  `spatialCurl_residual_congr` to the cut flows, which are not shown to have the properties of
  Theorem 1.1. `NavierStokes.ForceCurl.exists_curl_ne_zero_of_curlLowerAt` gives the hypothesis
  of `not_localSingularity_of_curl_ne_zero` from lower bounds for the curl in the bands, so
  `NavierStokes.ForceCurl.not_localSingularity_of_curlLowerAt` is a case of it
  (`NavierStokes.ForceCurl.Relations`). Outside the folder:
  `NavierStokes.AnalyticForce.CurlReduction`, `NavierStokes.AnalyticForce.Gaps` and
  `NavierStokes.AnalyticForce.Potential`.

## What stays open

The hypotheses are not proved in this module for any field: the lower bound for the curl on the
bands (`not_gevreyAt_of_curl_band_lower`), and the points with nonzero curl of the residual or
of the force in every cylinder below the point
(`exists_residual_ne_zero_of_residual_curl_ne_zero`,
`not_localSingularity_of_residual_curl_ne_zero`, `not_localSingularity_of_curl_ne_zero`).
Without them the module says that the curl of the force is the same for every pressure at the
times `0 < t < 1`, and that it is flat at `(1, 0)` for every pressure once it is flat for one.
The force of another pressure need not be flat at `(1, 0)`: the gradient of a smooth potential
of compact support in positive time can be subtracted (`CandidateProperties.gauge` of
`NavierStokes.Relax.Work`), and it need not vanish at `(1, 0)`. This example is on paper, not a
Lean statement. Only the spatial curl is flat for every pressure. Flatness passes to the
spatial curl for a field that is smooth at the point; `FlatAt` alone does not ask for
smoothness, and for a field that is not smooth at the point nothing is proved. The equality of
the curls is proved at the times `0 < t < 1` only: the properties of Theorem 1.1 do not fix the
force at later times. Nothing is said about the forces of another velocity. Gevrey class and
analyticity are meant for functions of `(t, x)` together, on balls of `ℝ × ℝ³`. An unforced
local singularity is meant in the sense of `NavierStokesR3.Reduction.LocalSingularity`: the
velocity and the pressure are smooth and solve the unforced equations on the whole backward
cylinder; nothing is said about weaker notions of a solution near the point.

## Implementation notes

Supporting lemmas. For functions between real normed spaces:

* `flatAt_fderiv`, `flatAt_clm_comp`, `flatAt_add`, `flatAt_congr`: flatness at a point passes
  to the derivative `Df` (no smoothness is asked), to `L ∘ f` for a continuous linear map `L` and
  to sums (for functions that are smooth at the point), and to every function that agrees with
  `f` near the point.
* `gevreyBound_fderiv`: Gevrey bounds of order `s` with constants `C`, `R` for `f` on a set give
  Gevrey bounds of order `s` with constants `|C| |R|`, `|R| 2^(max s 0)` for `Df` on that set,
  for every real `s`.
* `gevreyAt_fderiv`, `gevreyAt_clm_comp`, `gevreyAt_congr`: the Gevrey class `s` near a point
  passes to `Df`, to `L ∘ f` for a continuous linear map `L`, and to every function that agrees
  with `f` near the point, for every real `s`.

For fields on space-time, pressures and residuals:

* At a point where the field is differentiable, its spatial curl is a fixed continuous linear
  map applied to its space-time derivative. This is the lemma `spatialCurl_eq_full` of
  `NavierStokes.Base.Bounds.Residual.Rates`.
* `contDiff_spatialCurl`: the spatial curl of a field that is smooth on space-time is smooth on
  space-time.
* `contDiff_slice_of_contDiffOn`: the spatial slices at the times `0 < t < 1` of a function that
  is smooth on `[0, 1) × ℝ³` are `C²`.
* `spatialCurl_residual_of_candidate`: for fields `(u, p, f)` with the properties of
  Theorem 1.1, at every `(t, x)` with `0 < t < 1` the spatial curl of the residual of `(u, p)`
  is the spatial curl of `f`.
* `spatialCurl_residual_eq_zero_of_unforced`: where the residual of `(u, q)` vanishes on a
  neighbourhood of a point and the spatial slices of `q` and `p` are `C²` at the point, the
  residual of `(u, p)` has zero spatial curl at the point.

On an open set on which `f` is differentiable, `spatialCurl f` is the composition of
`curlLinear ∘ spaceRestriction` with `Df` (`spatialCurl_eq_full`). The three transfer theorems
for the spatial curl are this identity together with the lemmas for `Df`, for `L ∘ f` and for
functions that agree near the point; no sums are needed. `flatAt_spatialCurl_of_candidate` uses
the flatness of `f` only through the flatness of its spatial curl
(`flatAt_spatialCurl_congr_of_candidate`). `not_gevreyAt_of_curl_band_lower` is stated for one
field, and the forces of two pressures enter only where it is applied. The lemmas for
functions between real normed spaces do not use the construction and can move next to `FlatAt`
and `GevreyAt` in `NavierStokes.Robustness.Gevrey`. The statements for forces are corollaries of
the statements for residuals: for fields with the properties of Theorem 1.1 the force is the
residual at the times `0 < t < 1` (`spatialCurl_residual_of_candidate`). The statements for
residuals ask for no force and no equation, so they also apply to fields that are not shown to
have these properties (`NavierStokes.ForceCurl.Truncated`). No private declaration of another
file is used.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Theorem 1.1.
* P. Constantin, M. Ignatova, V. Vicol, *Regularity of asymptotically axisymmetric solutions to
  the 3D Navier–Stokes equations with analytic forcing*, arXiv:2609.20803.
* B. Ingimarson, I. Kukavica, Q. Xu, *Regularity of asymptotically axisymmetric Navier–Stokes
  flows with rotationally invariant curl of the force*, arXiv:2610.25531.
* D. Giménez, *A quasianalytic obstruction for flat forcing at the singular point of the OpenAI
  Navier–Stokes construction*, Zenodo, doi:10.5281/zenodo.22925482. Remark 5.3: the criterion
  that a flat function with lower bounds `exp (-C l²)` on the bands is of no Gevrey class, which
  `not_gevreyAt_of_curl_band_lower` applies to the spatial curl; the note leaves the lower bound
  open.
* D. Giménez, *Rotation invariance of the curl of the force replaces analyticity in the
  regularity theorem of Constantin, Ignatova and Vicol*, Zenodo, doi:10.5281/zenodo.23021281.
  Corollaries 3 and 4: on paper, under the two structural properties of Constantin, Ignatova
  and Vicol, the curl of the force vanishes on no cylinder at the singular point, which is the
  hypothesis of `not_localSingularity_of_curl_ne_zero`.
-/

noncomputable section

open Set Filter
open scoped Topology ContDiff Nat

namespace NavierStokes.ForceCurl

open ProblemStatement
open NavierStokes.SpatialCurl (spatialCurl)
open Core.SpatialCurl (curlLinear)
open ResidualStability (spaceRestriction)

/-! ## Flat points and Gevrey classes: derivatives, linear maps, sums -/

section General

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- A function that agrees near `x₀` with a function that is flat at `x₀` is flat at `x₀`. -/
theorem flatAt_congr {f g : E → F} {x₀ : E} (hflat : FlatAt f x₀) (h : f =ᶠ[𝓝 x₀] g) :
    FlatAt g x₀ := fun m ↦
  (h.iteratedFDeriv ℝ m).eq_of_nhds.symm.trans (hflat m)

/-- The derivative `Df` of a function `f` that is flat at `x₀` is flat at `x₀`. No smoothness is
asked: the derivative of order `m` of `Df` and the derivative of order `m + 1` of `f` have the
same norm. -/
theorem flatAt_fderiv {f : E → F} {x₀ : E} (hflat : FlatAt f x₀) : FlatAt (fderiv ℝ f) x₀ :=
  fun m ↦ norm_eq_zero.1 (by rw [norm_iteratedFDeriv_fderiv, hflat (m + 1), norm_zero])

/-- The composition `L ∘ f` of a continuous linear map `L` with a function `f` that is smooth
at `x₀` and flat at `x₀` is flat at `x₀`. -/
theorem flatAt_clm_comp (L : F →L[ℝ] G) {f : E → F} {x₀ : E} (hf : ContDiffAt ℝ ∞ f x₀)
    (hflat : FlatAt f x₀) : FlatAt (L ∘ f) x₀ := fun m ↦
  norm_le_zero_iff.1 ((L.norm_iteratedFDeriv_comp_left hf (mod_cast le_top)).trans_eq
    (by rw [hflat m, norm_zero, mul_zero]))

/-- The sum of two functions that are smooth at `x₀` and flat at `x₀` is flat at `x₀`. -/
theorem flatAt_add {f g : E → F} {x₀ : E} (hf : ContDiffAt ℝ ∞ f x₀) (hg : ContDiffAt ℝ ∞ g x₀)
    (hflatf : FlatAt f x₀) (hflatg : FlatAt g x₀) : FlatAt (f + g) x₀ := fun m ↦ by
  rw [iteratedFDeriv_add_apply (hf.of_le (mod_cast le_top)) (hg.of_le (mod_cast le_top)),
    hflatf m, hflatg m, add_zero]

/-- A function that agrees near `x₀` with a function of Gevrey class `s` near `x₀` is of Gevrey
class `s` near `x₀`. -/
theorem gevreyAt_congr {s : ℝ} {f g : E → F} {x₀ : E} (hf : GevreyAt s f x₀)
    (h : f =ᶠ[𝓝 x₀] g) : GevreyAt s g x₀ := by
  obtain ⟨ρ, hρ, hsm, C, R, hG⟩ := hf
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 h
  have hsub : Metric.ball x₀ (min ρ ε) ⊆ Metric.ball x₀ ρ :=
    Metric.ball_subset_ball (min_le_left _ _)
  have heq : EqOn f g (Metric.ball x₀ (min ρ ε)) := fun y hy ↦
    hball y (Metric.ball_subset_ball (min_le_right _ _) hy)
  refine ⟨min ρ ε, lt_min hρ hε, (hsm.mono hsub).congr fun y hy ↦ (heq hy).symm, C, R,
    fun m y hy ↦ ?_⟩
  rw [← ((heq.eventuallyEq_of_mem (Metric.isOpen_ball.mem_nhds hy)).iteratedFDeriv ℝ m).eq_of_nhds]
  exact hG m y (hsub hy)

/-- For every real `s` and every natural number `m`, `(m + 1)ˢ ≤ (2^(max s 0))ᵐ`. -/
private theorem succ_rpow_le (s : ℝ) (m : ℕ) :
    ((m : ℝ) + 1) ^ s ≤ ((2 : ℝ) ^ max s 0) ^ m := by
  have h1 : (1 : ℝ) ≤ (m : ℝ) + 1 := by
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    linarith
  have h2 : (m : ℝ) + 1 ≤ (2 : ℝ) ^ m := by
    exact_mod_cast Nat.succ_le_of_lt (Nat.lt_two_pow_self (n := m))
  calc
    ((m : ℝ) + 1) ^ s ≤ ((m : ℝ) + 1) ^ max s 0 :=
      Real.rpow_le_rpow_of_exponent_le h1 (le_max_left _ _)
    _ ≤ ((2 : ℝ) ^ m) ^ max s 0 := Real.rpow_le_rpow (by positivity) h2 (le_max_right _ _)
    _ = ((2 : ℝ) ^ max s 0) ^ m := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_comm,
        Real.rpow_mul (by norm_num), Real.rpow_natCast]

/-- **Gevrey bounds of the derivative.** If `f` has the Gevrey bounds of order `s` with constants
`C`, `R` on a set, its derivative `Df` has the Gevrey bounds of order `s` with constants
`|C| |R|` and `|R| 2^(max s 0)` on that set, for every real `s`. No smoothness is asked. -/
theorem gevreyBound_fderiv {s C R : ℝ} {f : E → F} {U : Set E} (hG : GevreyBound s C R f U) :
    GevreyBound s (|C| * |R|) (|R| * 2 ^ max s 0) (fderiv ℝ f) U := by
  intro m y hy
  have hfac : ((m + 1)! : ℝ) ^ s = ((m : ℝ) + 1) ^ s * (m ! : ℝ) ^ s := by
    rw [Nat.factorial_succ]
    push_cast
    rw [Real.mul_rpow (by positivity) (by positivity)]
  have hpow0 : 0 ≤ (m ! : ℝ) ^ s := Real.rpow_nonneg (by positivity) _
  calc
    ‖iteratedFDeriv ℝ m (fderiv ℝ f) y‖ = ‖iteratedFDeriv ℝ (m + 1) f y‖ :=
      norm_iteratedFDeriv_fderiv
    _ ≤ C * R ^ (m + 1) * ((m + 1)! : ℝ) ^ s := hG (m + 1) y hy
    _ ≤ |C| * |R| ^ (m + 1) * ((m + 1)! : ℝ) ^ s := by
      refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (by positivity) _)
      calc
        C * R ^ (m + 1) ≤ |C * R ^ (m + 1)| := le_abs_self _
        _ = |C| * |R| ^ (m + 1) := by rw [abs_mul, abs_pow]
    _ = |C| * |R| * |R| ^ m * ((m : ℝ) + 1) ^ s * (m ! : ℝ) ^ s := by
      rw [hfac]
      ring
    _ ≤ |C| * |R| * |R| ^ m * ((2 : ℝ) ^ max s 0) ^ m * (m ! : ℝ) ^ s :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (succ_rpow_le s m) (by positivity)) hpow0
    _ = |C| * |R| * (|R| * 2 ^ max s 0) ^ m * (m ! : ℝ) ^ s := by
      rw [mul_pow]
      ring

/-- **Gevrey classes are closed under differentiation.** The derivative `Df` of a function of
Gevrey class `s` near `x₀` is of Gevrey class `s` near `x₀`, for every real `s`. -/
theorem gevreyAt_fderiv {s : ℝ} {f : E → F} {x₀ : E} (hf : GevreyAt s f x₀) :
    GevreyAt s (fderiv ℝ f) x₀ := by
  obtain ⟨ρ, hρ, hsm, C, R, hG⟩ := hf
  exact ⟨ρ, hρ, hsm.fderiv_of_isOpen Metric.isOpen_ball (by simp), _, _, gevreyBound_fderiv hG⟩

/-- The composition `L ∘ f` of a continuous linear map `L` with a function `f` of Gevrey class
`s` near `x₀` is of Gevrey class `s` near `x₀`, for every real `s`. -/
theorem gevreyAt_clm_comp (L : F →L[ℝ] G) {s : ℝ} {f : E → F} {x₀ : E}
    (hf : GevreyAt s f x₀) : GevreyAt s (L ∘ f) x₀ := by
  obtain ⟨ρ, hρ, hsm, C, R, hG⟩ := hf
  refine ⟨ρ, hρ, L.contDiff.comp_contDiffOn hsm, ‖L‖ * C, R, fun m y hy ↦ ?_⟩
  calc
    ‖iteratedFDeriv ℝ m (L ∘ f) y‖ ≤ ‖L‖ * ‖iteratedFDeriv ℝ m f y‖ :=
      L.norm_iteratedFDeriv_comp_left (hsm.contDiffAt (Metric.isOpen_ball.mem_nhds hy))
        (mod_cast le_top)
    _ ≤ ‖L‖ * (C * R ^ m * (m ! : ℝ) ^ s) :=
      mul_le_mul_of_nonneg_left (hG m y hy) (norm_nonneg _)
    _ = ‖L‖ * C * R ^ m * (m ! : ℝ) ^ s := by ring

end General

/-! ## The spatial curl of a field on space-time -/

-- At a point `z` where the field `f` on space-time is differentiable, its spatial curl is the
-- value of the continuous linear map `curlLinear ∘ spaceRestriction` at the derivative of `f`.
-- This is a lemma of the default library.
open NavierStokes.BaseResidual (spatialCurl_eq_full)

/-- **The spatial curl keeps the Gevrey class.** If a field `f` on space-time is of Gevrey class
`s` near `z` (smooth on a ball around `z`, with bounds `‖Dᵐ f‖ ≤ C Rᵐ (m!)ˢ` there), so is its
spatial curl, for every real `s`.

Why it matters: a field of a Gevrey class near the singular point has a curl of that class, so
a curl of no Gevrey class excludes every Gevrey class for the field
(`not_gevreyAt_of_curl_band_lower`).
Proof idea: near `z` the curl is a continuous linear map applied to the derivative
(`spatialCurl_eq_full`); the Gevrey class passes to the derivative and through a continuous
linear map. -/
theorem gevreyAt_spatialCurl {s : ℝ} {f : VelocityField} {z : SpaceTime}
    (hf : GevreyAt s f z) : GevreyAt s (spatialCurl f) z := by
  have hev : ∀ᶠ y in 𝓝 z, DifferentiableAt ℝ f y := by
    obtain ⟨ρ, hρ, hsm, -⟩ := hf
    filter_upwards [Metric.ball_mem_nhds z hρ] with y hy
    exact (hsm.contDiffAt (Metric.isOpen_ball.mem_nhds hy)).differentiableAt (by simp)
  exact gevreyAt_congr (gevreyAt_clm_comp (curlLinear.comp (spaceRestriction ℝ^3))
    (gevreyAt_fderiv hf)) (hev.mono fun _ hy ↦ (spatialCurl_eq_full hy).symm)

/-- **The spatial curl of a flat field is flat.** If a field `f` on space-time is smooth at `z`
and all its derivatives vanish at `z`, then all derivatives of its spatial curl vanish at `z`.

Why it matters: a force that is flat at the singular point has a flat curl, and the flatness of
the curl is what passes to the force of every pressure (`flatAt_spatialCurl_of_candidate`).
Proof idea: near `z` the curl is a continuous linear map applied to the derivative
(`spatialCurl_eq_full`); flatness passes to the derivative and, for a smooth function,
through a continuous linear map. -/
theorem flatAt_spatialCurl {f : VelocityField} {z : SpaceTime} (hf : ContDiffAt ℝ ∞ f z)
    (hflat : FlatAt f z) : FlatAt (spatialCurl f) z := by
  have hev : ∀ᶠ y in 𝓝 z, DifferentiableAt ℝ f y :=
    ((hf.of_le (m := 1) (by simp)).eventually (by simp)).mono fun _ hy ↦
      hy.differentiableAt (by simp)
  exact flatAt_congr (flatAt_clm_comp (curlLinear.comp (spaceRestriction ℝ^3))
    (hf.fderiv_right (by simp)) (flatAt_fderiv hflat))
    (hev.mono fun _ hy ↦ (spatialCurl_eq_full hy).symm)

/-- **The spatial curl of an analytic field is analytic.** The spatial curl of a field on
space-time that is real-analytic at `z` is real-analytic at `z`.

Why it matters: a curl that is not real-analytic at a point excludes analyticity of the field
at that point (`not_gevreyAt_of_curl_band_lower`).
Proof idea: near `z` the curl is a continuous linear map applied to the derivative of the
field (`spatialCurl_eq_full`), and the derivative of an analytic function is analytic. -/
theorem analyticAt_spatialCurl {f : VelocityField} {z : SpaceTime} (hf : AnalyticAt ℝ f z) :
    AnalyticAt ℝ (spatialCurl f) z :=
  (((curlLinear.comp (spaceRestriction ℝ^3)).analyticAt _).comp hf.fderiv).congr
    (hf.eventually_analyticAt.mono fun _ hy ↦ (spatialCurl_eq_full hy.differentiableAt).symm)

/-- The spatial curl of a field that is smooth on space-time is smooth on space-time. -/
theorem contDiff_spatialCurl {f : VelocityField} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (spatialCurl f) :=
  contDiff_iff_contDiffAt.2 fun _ ↦ SpatialCurl.contDiffAt_spatialCurl hf.contDiffAt (by simp)

/-! ## A flat spatial curl that is bounded below on the bands -/

/-- **A flat curl with a lower bound on the bands excludes every Gevrey class.** Let `g` be a
field on space-time whose spatial curl is flat at the singular point `(1, 0)`. Let `0 < h < 1/2`,
`X_b ≥ 0` and `K_c` real, and suppose that for infinitely many `l` there is a point `w` with
`t < 1`, similarity scale `q ≤ 2 · 2⁻ˡ` and `r² / 2 ≤ X_b q` at which the spatial curl of `g` has
norm at least `exp (-K_c l²)`. Then, as functions of `(t, x)`:

* the spatial curl of `g` is of Gevrey class `s` near `(1, 0)` for no real `s`, and is not
  real-analytic at `(1, 0)`: it is flat at `(1, 0)` and has the lower bound at points that tend
  to `(1, 0)` (`ForceGevrey.not_gevreyAt_of_band_lower`,
  `ForceGevrey.not_analyticAt_of_band_ne_zero`);
* hence `g` is of Gevrey class `s` near `(1, 0)` for no real `s`, and is not real-analytic at
  `(1, 0)`: either property would pass to the spatial curl (`gevreyAt_spatialCurl`,
  `analyticAt_spatialCurl`).

The statement for the curl does not change when the spatial gradient of a potential with `C²`
spatial slices is added to `g` (`spatialCurl_add_pressureGradient`). No smoothness of `g`, no
flatness of `g` itself and no equation are asked. The lower bound is a hypothesis: this file
does not prove it for any field.

Why it matters: with a lower bound for the curl of a force on the bands, it excludes every
Gevrey class and analyticity at the singular point for the force of every pressure
(`exists_not_gevreyAt_of_gaps`).
Proof idea: the criterion for a flat function with lower bounds at points that tend to the
point, applied to the curl; a Gevrey class or analyticity of the field would pass to its
curl. -/
@[answers analytic : lemma]
theorem not_gevreyAt_of_curl_band_lower {g : VelocityField} {h : ℝ} (hh : 0 < h)
    (hh1 : h < 1 / 2) (hflat : FlatAt (spatialCurl g) ((1 : ℝ), (0 : ℝ^3))) {Xb Kc : ℝ}
    (hXb : 0 ≤ Xb)
    (hlow : ∃ᶠ l : ℕ in atTop, ∃ w : SpaceTime, w.1 < 1 ∧
      PhysicalWaveSum.physicalQ h w ≤ 2 * ChartScales.Q l ∧
      AxisymmetricFields.radialEnergy w.2 ≤ Xb * PhysicalWaveSum.physicalQ h w ∧
      Real.exp (-Kc * (l : ℝ) ^ 2) ≤ ‖spatialCurl g w‖) :
    (∀ s : ℝ, ¬ GevreyAt s (spatialCurl g) ((1 : ℝ), (0 : ℝ^3))) ∧
      ¬ AnalyticAt ℝ (spatialCurl g) ((1 : ℝ), (0 : ℝ^3)) ∧
      (∀ s : ℝ, ¬ GevreyAt s g ((1 : ℝ), (0 : ℝ^3))) ∧
      ¬ AnalyticAt ℝ g ((1 : ℝ), (0 : ℝ^3)) := by
  have hG : ∀ s : ℝ, ¬ GevreyAt s (spatialCurl g) ((1 : ℝ), (0 : ℝ^3)) :=
    ForceGevrey.not_gevreyAt_of_band_lower hh hh1 hflat hXb hlow
  have hA : ¬ AnalyticAt ℝ (spatialCurl g) ((1 : ℝ), (0 : ℝ^3)) := by
    refine ForceGevrey.not_analyticAt_of_band_ne_zero hh hh1 hflat hXb (hlow.mono ?_)
    rintro l ⟨w, hw1, hq, hX, hb⟩
    exact ⟨w, hw1, hq, hX, norm_pos_iff.1 ((Real.exp_pos _).trans_le hb)⟩
  exact ⟨hG, hA, fun s hs ↦ hG s (gevreyAt_spatialCurl hs),
    fun ha ↦ hA (analyticAt_spatialCurl ha)⟩

/-! ## The curl of a gradient -/

/-- The gradient of a pressure whose spatial slice is `C²` at `x` is differentiable in space at
`x`. -/
theorem differentiableAt_pressureGradient {q : PressureField} {t : ℝ} {x : ℝ^3}
    (hq : ContDiffAt ℝ 2 (fun y : ℝ^3 ↦ q (t, y)) x) :
    DifferentiableAt ℝ (fun y : ℝ^3 ↦ pressureGradient q t y) x := by
  have hd : DifferentiableAt ℝ (fderiv ℝ (fun y : ℝ^3 ↦ q (t, y))) x :=
    (hq.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  unfold pressureGradient
  exact DifferentiableAt.fun_sum fun i _ ↦
    (hd.clm_apply (differentiableAt_const (coordinateVector i))).smul_const (coordinateVector i)

/-- **The curl of a gradient vanishes.** If the spatial slice of a pressure is `C²` at `x`, the
spatial curl of its gradient field vanishes at `(t, x)`: the second derivative is symmetric.

Why it matters: another pressure changes the residual by a gradient, so it does not change the
curl of the residual (`spatialCurl_residual_congr`).
Proof idea: each component of the curl of the gradient is a difference of two mixed second
derivatives of the slice, which agree. -/
theorem spatialCurl_pressureGradient {q : PressureField} {t : ℝ} {x : ℝ^3}
    (hq : ContDiffAt ℝ 2 (fun y : ℝ^3 ↦ q (t, y)) x) :
    spatialCurl (fun z ↦ pressureGradient q z.1 z.2) (t, x) = 0 := by
  have hd : DifferentiableAt ℝ (fderiv ℝ (fun y : ℝ^3 ↦ q (t, y))) x :=
    (hq.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hcomp (j : Fin 3) (v : ℝ^3) :
      fderiv ℝ (fun y : ℝ^3 ↦ pressureGradient q t y j) x v =
        fderiv ℝ (fderiv ℝ (fun y : ℝ^3 ↦ q (t, y))) x v (coordinateVector j) := by
    have h1 : (fun y : ℝ^3 ↦ pressureGradient q t y j) =
        fun y ↦ fderiv ℝ (fun y : ℝ^3 ↦ q (t, y)) y (coordinateVector j) :=
      funext fun y ↦ NavierStokesR3.AxisCurl.pressureGradient_apply q t y j
    rw [h1, fderiv_clm_apply hd (differentiableAt_const (coordinateVector j))]
    simp
  ext i
  change Core.SpatialCurl.curl (fun y : ℝ^3 ↦ pressureGradient q t y) x i = 0
  rw [Core.SpatialCurl.curl_apply (differentiableAt_pressureGradient hq), hcomp, hcomp]
  exact sub_eq_zero.2 ((hq.isSymmSndFDerivAt (by simp)).eq _ _)

/-- **Adding a gradient does not change the curl.** If the spatial slice of a pressure `q` is
`C²` at `x`, the fields `A` and `A + ∇q` have the same spatial curl at `(t, x)`. No regularity of
the field `A` is asked.

Why it matters: the Navier–Stokes residual is a field without the pressure plus the gradient of
the pressure, so this is the form in which its curl forgets the pressure.
Proof idea: the curl is linear in the spatial derivative and the gradient is differentiable in
space. If `A` is not differentiable in space at `x`, neither is the sum, and both curls are
the curl of the zero derivative. -/
theorem spatialCurl_add_pressureGradient (A : VelocityField) {q : PressureField} {t : ℝ}
    {x : ℝ^3} (hq : ContDiffAt ℝ 2 (fun y : ℝ^3 ↦ q (t, y)) x) :
    spatialCurl (fun z ↦ A z + pressureGradient q z.1 z.2) (t, x) = spatialCurl A (t, x) := by
  have hG := differentiableAt_pressureGradient hq
  have h0 : curlLinear (fderiv ℝ (fun y : ℝ^3 ↦ pressureGradient q t y) x) = 0 :=
    spatialCurl_pressureGradient hq
  change curlLinear (fderiv ℝ (fun y : ℝ^3 ↦ A (t, y) + pressureGradient q t y) x) =
    curlLinear (fderiv ℝ (fun y : ℝ^3 ↦ A (t, y)) x)
  by_cases hA : DifferentiableAt ℝ (fun y : ℝ^3 ↦ A (t, y)) x
  · rw [fderiv_fun_add hA hG, map_add, h0, add_zero]
  · have hAG : ¬ DifferentiableAt ℝ (fun y : ℝ^3 ↦ A (t, y) + pressureGradient q t y) x :=
      fun h ↦ hA (by simpa using h.fun_sub hG)
    rw [fderiv_zero_of_not_differentiableAt hA, fderiv_zero_of_not_differentiableAt hAG]

/-- **The spatial curl of the residual does not depend on the pressure.** If the spatial slices
of the pressures `p` and `q` at the time `t` are `C²` at `x`, the Navier–Stokes residuals of
`(u, q)` and of `(u, p)` at viscosity `ν` have the same spatial curl at `(t, x)`: each is one
field, which does not contain the pressure, plus the gradient of its pressure
(`spatialCurl_add_pressureGradient`). No regularity of the velocity is asked, and `ν` is any real
number.

Why it matters: the curl of the residual, and so of the force, is fixed by the velocity. The
statements of this folder that hold for every pressure rest on this fact.
Proof idea: both sides are the curl of the one field without the pressure, by
`spatialCurl_add_pressureGradient` for `q` and for `p`. -/
@[answers force : lemma]
theorem spatialCurl_residual_congr (ν : ℝ) (u : VelocityField) {p q : PressureField} {t : ℝ}
    {x : ℝ^3} (hp : ContDiffAt ℝ 2 (fun y : ℝ^3 ↦ p (t, y)) x)
    (hq : ContDiffAt ℝ 2 (fun y : ℝ^3 ↦ q (t, y)) x) :
    spatialCurl (fun z ↦ NavierStokesR3.ProblemStatement.navierStokesResidual ν u q z.1 z.2)
        (t, x) =
      spatialCurl (fun z ↦ NavierStokesR3.ProblemStatement.navierStokesResidual ν u p z.1 z.2)
        (t, x) :=
  (spatialCurl_add_pressureGradient _ hq).trans (spatialCurl_add_pressureGradient _ hp).symm

/-- The spatial slices at the times `0 < t < 1` of a function that is smooth on `[0, 1) × ℝ³`
(`preSingularDomain`) are `C²`. -/
theorem contDiff_slice_of_contDiffOn {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : SpaceTime → F} (hg : ContDiffOn ℝ ∞ g preSingularDomain) {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) : ContDiff ℝ 2 fun y : ℝ^3 ↦ g (t, y) :=
  (hg.contDiff_prodMk_right ⟨ht.1.le, ht.2⟩).of_le (by simp)

/-! ## The curl of the force for every pressure -/

/-- **For fields with the properties of Theorem 1.1 the force has the curl of the residual.**
Let `(u, p, f)` have the properties of Theorem 1.1 at viscosity `ν`. At every point `(t, x)` with
`0 < t < 1` the spatial curl of the Navier–Stokes residual of `(u, p)` at viscosity `ν` is the
spatial curl of `f`: at the time `t` the force is the residual. -/
theorem spatialCurl_residual_of_candidate {ν : ℝ} {u f : VelocityField} {p : PressureField}
    {K : Set ℝ^3} (hc : NavierStokesR3.ProblemStatement.CandidateProperties ν u p f K) {t : ℝ}
    (ht : t ∈ Set.Ioo (0 : ℝ) 1) (x : ℝ^3) :
    spatialCurl (fun z ↦ NavierStokesR3.ProblemStatement.navierStokesResidual ν u p z.1 z.2)
      (t, x) = spatialCurl f (t, x) :=
  congrArg (fun A : ℝ^3 → ℝ^3 ↦ Core.SpatialCurl.curl A x)
    (funext fun y ↦ hc.navier_stokes t ht y)

/-- **The curl of the force does not depend on the pressure.** Let the forces `f` and `f'` give
one velocity `u`, with the pressures `p` and `p'` and the compact sets `K` and `K'`, the
properties of Theorem 1.1 at viscosity `ν`. Then `f'` and `f` have the same spatial curl at every
point `(t, x)` with `0 < t < 1`: there each force has the curl of the residual of `u` with its
pressure (`spatialCurl_residual_of_candidate`), and the curl of the residual does not depend on
the pressure (`spatialCurl_residual_congr`).

Why it matters: before the singular time the curl of the force is a function of the velocity
alone. So a lower bound for it is a statement about the velocity, and it holds for every
pressure, force and compact set with which the velocity has the properties of Theorem 1.1.
Proof idea: at these times both forces are residuals of the one velocity, and the pressures of
the two flows are smooth before time one, so `spatialCurl_residual_congr` applies. -/
@[answers force : all]
theorem spatialCurl_eq_of_candidate {ν : ℝ} {u f f' : VelocityField} {p p' : PressureField}
    {K K' : Set ℝ^3} (hc : NavierStokesR3.ProblemStatement.CandidateProperties ν u p f K)
    (hc' : NavierStokesR3.ProblemStatement.CandidateProperties ν u p' f' K') {t : ℝ}
    (ht : t ∈ Set.Ioo (0 : ℝ) 1) (x : ℝ^3) : spatialCurl f' (t, x) = spatialCurl f (t, x) := by
  rw [← spatialCurl_residual_of_candidate hc ht, ← spatialCurl_residual_of_candidate hc' ht]
  exact spatialCurl_residual_congr ν u
    (contDiff_slice_of_contDiffOn hc.pressure_smooth ht).contDiffAt
    (contDiff_slice_of_contDiffOn hc'.pressure_smooth ht).contDiffAt

/-- **The flatness of the curl of the force at the singular point does not depend on the
pressure.** Let the forces `f` and `f'` give one velocity, with two pressures, the properties
of Theorem 1.1 at viscosity `ν`. If the spatial curl of `f` is flat at `(1, 0)`, so is the
spatial curl of `f'`: the two curls are smooth on space-time and agree at the times `0 < t < 1`,
whose closure contains `(1, 0)`.

Why it matters: the flatness of the curl at the singular point is a hypothesis of
`not_gevreyAt_of_curl_band_lower`; by this lemma it holds for the force of every pressure once
it holds for the force of one.
Proof idea: the difference of the two curls is smooth and vanishes on an open set whose closure
contains `(1, 0)`, so it is flat there (`flatAt_of_mem_closure`); add the flat curl of `f`. -/
theorem flatAt_spatialCurl_congr_of_candidate {ν : ℝ} {u f f' : VelocityField}
    {p p' : PressureField} {K K' : Set ℝ^3}
    (hc : NavierStokesR3.ProblemStatement.CandidateProperties ν u p f K)
    (hc' : NavierStokesR3.ProblemStatement.CandidateProperties ν u p' f' K')
    (hflat : FlatAt (spatialCurl f) ((1 : ℝ), (0 : ℝ^3))) :
    FlatAt (spatialCurl f') ((1 : ℝ), (0 : ℝ^3)) := by
  have hmem : ((1 : ℝ), (0 : ℝ^3)) ∈ closure (Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ^3)) := by
    rw [closure_prod_eq, closure_Ioo (zero_ne_one' ℝ), closure_univ]
    exact ⟨right_mem_Icc.2 zero_le_one, mem_univ _⟩
  have hsub : ContDiff ℝ ∞ (spatialCurl f' - spatialCurl f) :=
    (contDiff_spatialCurl hc'.force_smooth).sub (contDiff_spatialCurl hc.force_smooth)
  have hdiff : FlatAt (spatialCurl f' - spatialCurl f) ((1 : ℝ), (0 : ℝ^3)) :=
    flatAt_of_mem_closure hsub (isOpen_Ioo.prod isOpen_univ)
      (fun w hw ↦ sub_eq_zero.2 (spatialCurl_eq_of_candidate hc hc' hw.1 w.2)) hmem
  have h := flatAt_add hsub.contDiffAt (contDiff_spatialCurl hc.force_smooth).contDiffAt hdiff
    hflat
  rwa [sub_add_cancel] at h

/-- **The curl of the force is flat at the singular point for every pressure.** Let the forces
`f` and `f'` give one velocity, with two pressures, the properties of Theorem 1.1 at viscosity
`ν`. If `f` is flat at `(1, 0)`, the spatial curl of `f'` is flat at `(1, 0)`.

Why it matters: the force of the construction is flat at `(1, 0)` (`GappedFlow.Flow.flat`), so
the curl of every force that gives its velocity the properties of Theorem 1.1 is flat there.
Proof idea: the curl of the flat force `f` is flat (`flatAt_spatialCurl`); then
`flatAt_spatialCurl_congr_of_candidate`. -/
theorem flatAt_spatialCurl_of_candidate {ν : ℝ} {u f f' : VelocityField} {p p' : PressureField}
    {K K' : Set ℝ^3} (hc : NavierStokesR3.ProblemStatement.CandidateProperties ν u p f K)
    (hc' : NavierStokesR3.ProblemStatement.CandidateProperties ν u p' f' K')
    (hflat : FlatAt f ((1 : ℝ), (0 : ℝ^3))) :
    FlatAt (spatialCurl f') ((1 : ℝ), (0 : ℝ^3)) :=
  flatAt_spatialCurl_congr_of_candidate hc hc'
    (flatAt_spatialCurl hc.force_smooth.contDiffAt hflat)

/-- **The curl of the force for every pressure.** Let the forces `f` and `f'` give one velocity,
with two pressures, the properties of Theorem 1.1 at viscosity `ν`, and let `f` be flat at the
singular point `(1, 0)`. Then `f'` and `f` have the same spatial curl at every point `(t, x)`
with `0 < t < 1`, and the spatial curl of `f'` is flat at `(1, 0)`. This is
`spatialCurl_eq_of_candidate` and `flatAt_spatialCurl_of_candidate` together.

Why it matters: `exists_not_gevreyAt_of_gaps` uses the two facts in this form to pass from the
force of the construction to the force of another pressure.
Proof idea: the pair of the two named statements. -/
theorem curl_force_gauge {ν : ℝ} {u f f' : VelocityField} {p p' : PressureField}
    {K K' : Set ℝ^3} (hc : NavierStokesR3.ProblemStatement.CandidateProperties ν u p f K)
    (hc' : NavierStokesR3.ProblemStatement.CandidateProperties ν u p' f' K')
    (hflat : FlatAt f ((1 : ℝ), (0 : ℝ^3))) :
    (∀ t ∈ Set.Ioo (0 : ℝ) 1, ∀ x, spatialCurl f' (t, x) = spatialCurl f (t, x)) ∧
      FlatAt (spatialCurl f') ((1 : ℝ), (0 : ℝ^3)) :=
  ⟨fun _ ht x ↦ spatialCurl_eq_of_candidate hc hc' ht x,
    flatAt_spatialCurl_of_candidate hc hc' hflat⟩

/-! ## No unforced local singularity where the curl of the residual is not zero -/

/-- A property that holds at a point of every backward parabolic cylinder below `(1, x₀)` holds
at a point of every such cylinder whose time lies in `(0, 1)`: the cylinders are nested, and
those of radius at most one lie in these times. -/
private theorem exists_mem_cylinder_time {x₀ : ℝ^3} {P : SpaceTime → Prop}
    (h : ∀ ρ : ℝ, 0 < ρ → ∃ w ∈ NavierStokesR3.Reduction.cylinder ((1 : ℝ), x₀) ρ, P w)
    {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ w ∈ NavierStokesR3.Reduction.cylinder ((1 : ℝ), x₀) ρ, w.1 ∈ Ioo (0 : ℝ) 1 ∧ P w := by
  have hρ' : 0 < min ρ 1 := lt_min hρ one_pos
  obtain ⟨w, hw, hP⟩ := h _ hρ'
  exact ⟨w, prod_mono (Ioo_subset_Ioo (sub_le_sub_left (pow_le_pow_left₀ hρ'.le
      (min_le_left _ _) 2) _) le_rfl) (Metric.ball_subset_ball (min_le_left _ _)) hw,
    NavierStokesR3.Reduction.cylinder_time_mem x₀ hρ' (min_le_right _ _) hw, hP⟩

/-- **Where a velocity with one pressure solves the unforced equations, its residual with
another pressure has zero spatial curl.** If the Navier–Stokes residual of `(u, q)` at viscosity
`ν` vanishes on a neighbourhood of a point `w` of space-time, and the spatial slices of `q` and
of `p` at the time of `w` are `C²` at `w`, then the spatial curl of the residual of `(u, p)` at
viscosity `ν` vanishes at `w`: the two residuals have the same spatial curl
(`spatialCurl_residual_congr`). No regularity of the velocity is asked. -/
theorem spatialCurl_residual_eq_zero_of_unforced {ν : ℝ} {u : VelocityField}
    {p q : PressureField} {w : SpaceTime}
    (h0 : (fun y : SpaceTime ↦
      NavierStokesR3.ProblemStatement.navierStokesResidual ν u q y.1 y.2) =ᶠ[𝓝 w] fun _ ↦ 0)
    (hq : ContDiffAt ℝ 2 (fun y : ℝ^3 ↦ q (w.1, y)) w.2)
    (hp : ContDiffAt ℝ 2 (fun y : ℝ^3 ↦ p (w.1, y)) w.2) :
    spatialCurl (fun y ↦ NavierStokesR3.ProblemStatement.navierStokesResidual ν u p y.1 y.2) w =
      0 := by
  calc
    spatialCurl (fun y ↦ NavierStokesR3.ProblemStatement.navierStokesResidual ν u p y.1 y.2) w
        = spatialCurl
            (fun y ↦ NavierStokesR3.ProblemStatement.navierStokesResidual ν u q y.1 y.2) w :=
      spatialCurl_residual_congr ν u hq hp
    _ = 0 := by
      rw [SpatialCurl.spatialCurl_eq_of_eventuallyEq h0]
      exact Core.SpatialCurl.curl_zero _

/-- **Where the curl of the residual is not zero, no smooth pressure makes the velocity solve
the unforced equations.** Let `u` be a velocity and `p` a pressure whose spatial slices at the
times `0 < t < 1` are `C²`, and suppose that every backward parabolic cylinder below the point
`(1, x₀)` has a point where the spatial curl of the residual of `(u, p)` at viscosity `ν` is not
zero. Then for every radius `r > 0` and every pressure `q` whose spatial slices are `C²` at the
points of the backward parabolic cylinder of radius `r` below `(1, x₀)` (in particular every
pressure that is smooth on that cylinder), there is a point of that cylinder where the residual
of `(u, q)` at viscosity `ν` is not zero. If it vanished on the cylinder, the curl of the
residual of `(u, p)` would vanish there (`spatialCurl_residual_eq_zero_of_unforced`). No
property of Theorem 1.1 is asked: no force, no equation for `(u, p)`, no support and no
regularity of `u`. The points with nonzero curl are a hypothesis.

Why it matters: nonzero curl of the residual with one pressure, at points in every backward
cylinder below the point, shows that no pressure with `C²` slices removes the force on such a
cylinder.
Proof idea: by contradiction. The cylinder of radius `min r 1` lies in the cylinder of radius
`r` and in the times `0 < t < 1`, and it has a point with nonzero curl. If the residual of
`(u, q)` vanished on the cylinder of radius `r`, the curl of the residual of `(u, p)` would
vanish at that point. -/
theorem exists_residual_ne_zero_of_residual_curl_ne_zero {ν : ℝ} {u : VelocityField}
    {p : PressureField} (hp : ∀ t ∈ Ioo (0 : ℝ) 1, ContDiff ℝ 2 fun y : ℝ^3 ↦ p (t, y))
    {x₀ : ℝ^3} (hne : ∀ ρ : ℝ, 0 < ρ →
      ∃ w ∈ NavierStokesR3.Reduction.cylinder ((1 : ℝ), x₀) ρ, spatialCurl (fun y ↦
        NavierStokesR3.ProblemStatement.navierStokesResidual ν u p y.1 y.2) w ≠ 0)
    {q : PressureField} {r : ℝ} (hr : 0 < r)
    (hq : ∀ w ∈ NavierStokesR3.Reduction.cylinder ((1 : ℝ), x₀) r,
      ContDiffAt ℝ 2 (fun y : ℝ^3 ↦ q (w.1, y)) w.2) :
    ∃ w ∈ NavierStokesR3.Reduction.cylinder ((1 : ℝ), x₀) r,
      NavierStokesR3.ProblemStatement.navierStokesResidual ν u q w.1 w.2 ≠ 0 := by
  by_contra hcon
  have hzero : ∀ w ∈ NavierStokesR3.Reduction.cylinder ((1 : ℝ), x₀) r,
      NavierStokesR3.ProblemStatement.navierStokesResidual ν u q w.1 w.2 = 0 :=
    fun w hw ↦ by_contra fun h ↦ hcon ⟨w, hw, h⟩
  obtain ⟨w, hw, hwt, hw0⟩ := exists_mem_cylinder_time hne hr
  exact hw0 (spatialCurl_residual_eq_zero_of_unforced (eventuallyEq_of_mem
    ((NavierStokesR3.Reduction.isOpen_cylinder _ r).mem_nhds hw) fun y hy ↦ hzero y hy)
    (hq w hw) (hp w.1 hwt).contDiffAt)

/-- **An unforced local singularity is a smooth unforced realization on its cylinder.** Let `u`
be a velocity, `q` a pressure, `z` a point of space-time and `r` a radius. Suppose that, if
`r > 0` and the spatial slices of `q` are `C²` at the points of the backward parabolic cylinder
of radius `r` below `z`, the residual of `(u, q)` at viscosity `ν` is not zero at some point of
that cylinder. Then `u` with the pressure `q` is not an unforced local singularity at viscosity
`ν` on that cylinder. The proof uses three clauses of
`NavierStokesR3.Reduction.LocalSingularity` and no other: the radius is positive, the pressure
is smooth on the cylinder, and the residual vanishes there. The smoothness and the divergence
of the velocity, the energy bound and the unbounded speed are not used.

Why it matters: it turns a residual that does not vanish on a cylinder into the exclusion of an
unforced local singularity on that cylinder. The statements of this folder on local
singularities are corollaries of statements on residuals through this lemma. -/
theorem not_localSingularity_of_exists_residual_ne_zero {ν : ℝ} {u : VelocityField}
    {q : PressureField} {z : SpaceTime} {r : ℝ}
    (h : 0 < r → (∀ w ∈ NavierStokesR3.Reduction.cylinder z r,
        ContDiffAt ℝ 2 (fun y : ℝ^3 ↦ q (w.1, y)) w.2) →
      ∃ w ∈ NavierStokesR3.Reduction.cylinder z r,
        NavierStokesR3.ProblemStatement.navierStokesResidual ν u q w.1 w.2 ≠ 0) :
    ¬ NavierStokesR3.Reduction.LocalSingularity ν u q z r := by
  intro hq
  obtain ⟨w, hw, hw0⟩ := h hq.radius_pos fun w hw ↦ ((hq.pressure_smooth.contDiffAt
    ((NavierStokesR3.Reduction.isOpen_cylinder z r).mem_nhds hw)).comp w.2
    (contDiffAt_const.prodMk contDiffAt_id)).of_le (by simp)
  exact hw0 (hq.unforced w hw)

/-- **Where the curl of the residual is not zero, there is no unforced local singularity.**
Let `u` be a velocity and `p` a pressure whose spatial slices at the times `0 < t < 1` are `C²`,
and suppose that every backward parabolic cylinder below the point `(1, x₀)` has a point where
the spatial curl of the residual of `(u, p)` at viscosity `ν` is not zero. Then for every
pressure `q` and every radius `r`, `u` with the pressure `q` is not an unforced local
singularity at viscosity `ν` on the cylinder of radius `r` below `(1, x₀)`
(`NavierStokesR3.Reduction.LocalSingularity`). This is the corollary of
`exists_residual_ne_zero_of_residual_curl_ne_zero` for the three clauses of the definition that
`not_localSingularity_of_exists_residual_ne_zero` names; the other clauses are not used. No
property of Theorem 1.1 is asked. The points with nonzero curl are a hypothesis.

Why it matters: the curl of the residual with one pressure decides for all pressures. Where it
is not zero at points arbitrarily close below a point, the force cannot be removed there by a
change of the pressure.
Proof idea: an unforced local singularity with a pressure `q` has a smooth pressure and a
residual that vanishes on its cylinder; then the curl of the residual of `(u, p)` would vanish
at the points of the cylinder with `0 < t < 1`, against the hypothesis. -/
@[answers force : all]
theorem not_localSingularity_of_residual_curl_ne_zero {ν : ℝ} {u : VelocityField}
    {p : PressureField} (hp : ∀ t ∈ Ioo (0 : ℝ) 1, ContDiff ℝ 2 fun y : ℝ^3 ↦ p (t, y))
    {x₀ : ℝ^3} (hne : ∀ ρ : ℝ, 0 < ρ →
      ∃ w ∈ NavierStokesR3.Reduction.cylinder ((1 : ℝ), x₀) ρ, spatialCurl (fun y ↦
        NavierStokesR3.ProblemStatement.navierStokesResidual ν u p y.1 y.2) w ≠ 0)
    (q : PressureField) (r : ℝ) :
    ¬ NavierStokesR3.Reduction.LocalSingularity ν u q ((1 : ℝ), x₀) r :=
  not_localSingularity_of_exists_residual_ne_zero fun hr hq ↦
    exists_residual_ne_zero_of_residual_curl_ne_zero hp hne hr hq

/-- **Where the curl of the force is not zero, there is no unforced local singularity.** Let
`(u, p, f)` have the properties of Theorem 1.1 at viscosity `ν`, and suppose that every backward
parabolic cylinder below the point `(1, x₀)` has a point where the spatial curl of `f` is not
zero. Then for every pressure `q` and every radius `r`, `u` with the pressure `q` is not an
unforced local singularity at viscosity `ν` on the cylinder of radius `r` below `(1, x₀)`
(`NavierStokesR3.Reduction.LocalSingularity`). This is
`not_localSingularity_of_residual_curl_ne_zero` for the residual of `(u, p)`, which has the
spatial curl of `f` at the times `0 < t < 1` (`spatialCurl_residual_of_candidate`). The points
with nonzero curl are a hypothesis.

Why it matters: for a flow of Theorem 1.1 the hypothesis is a property of its force, and the
conclusion holds for every pressure, not only for the pressure of the flow. -/
theorem not_localSingularity_of_curl_ne_zero {ν : ℝ} {u f : VelocityField} {p : PressureField}
    {K : Set ℝ^3} (hc : NavierStokesR3.ProblemStatement.CandidateProperties ν u p f K)
    {x₀ : ℝ^3} (hne : ∀ ρ : ℝ, 0 < ρ →
      ∃ w ∈ NavierStokesR3.Reduction.cylinder ((1 : ℝ), x₀) ρ, spatialCurl f w ≠ 0)
    (q : PressureField) (r : ℝ) :
    ¬ NavierStokesR3.Reduction.LocalSingularity ν u q ((1 : ℝ), x₀) r := by
  refine not_localSingularity_of_residual_curl_ne_zero
    (fun _ ht ↦ contDiff_slice_of_contDiffOn hc.pressure_smooth ht) (fun ρ hρ ↦ ?_) q r
  obtain ⟨w, hw, hwt, hw0⟩ := exists_mem_cylinder_time hne hρ
  exact ⟨w, hw, by rwa [← Prod.mk.eta (p := w), spatialCurl_residual_of_candidate hc hwt]⟩

/-- **The points of the bands enter every backward cylinder below the singular point.** Let
`0 < h < 1/2` and `X_b ≥ 0`, and let `P l w` be a property of a band `l` and a point `w` of
space-time such that for infinitely many `l` there is a point `w` with `t < 1`, similarity scale
`q ≤ 2 · 2⁻ˡ`, `r² / 2 ≤ X_b q` and `P l w`. Then the backward parabolic cylinder of every radius
`ρ > 0` below `(1, 0)` contains a point `w` with `P l w` for some `l`.

Why it matters: the points of the bands at which the curl is bounded below lie in every
backward cylinder below the singular point. So lower bounds in the bands give the hypothesis of
`exists_residual_ne_zero_of_residual_curl_ne_zero`.
Proof idea: such a point of band `l ≥ 1` is within a constant times `2^(-(1/2 - h) l)` of
`(1, 0)` (`ForceGevrey.norm_sub_singular_le_pow`), and this tends to zero. -/
theorem exists_mem_cylinder_of_band {h : ℝ} (hh : 0 < h) (hh1 : h < 1 / 2) {Xb : ℝ}
    (hXb : 0 ≤ Xb) {P : ℕ → SpaceTime → Prop}
    (hP : ∃ᶠ l : ℕ in atTop, ∃ w : SpaceTime, w.1 < 1 ∧
      PhysicalWaveSum.physicalQ h w ≤ 2 * ChartScales.Q l ∧
      AxisymmetricFields.radialEnergy w.2 ≤ Xb * PhysicalWaveSum.physicalQ h w ∧ P l w)
    {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ (l : ℕ) (w : SpaceTime),
      w ∈ NavierStokesR3.Reduction.cylinder ((1 : ℝ), (0 : ℝ^3)) ρ ∧ P l w := by
  have hr0 : (0 : ℝ) < (2 : ℝ) ^ (-(1 / 2 - h)) := Real.rpow_pos_of_pos (by norm_num) _
  have hlt1 : (2 : ℝ) ^ (-(1 / 2 - h)) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have htend : Tendsto (fun l : ℕ ↦ Real.sqrt (2 * Xb + 1) * (2 : ℝ) ^ (1 / 2 - h) *
      ((2 : ℝ) ^ (-(1 / 2 - h))) ^ l) atTop (𝓝 0) := by
    have h0 := (tendsto_pow_atTop_nhds_zero_of_lt_one hr0.le hlt1).const_mul
      (Real.sqrt (2 * Xb + 1) * (2 : ℝ) ^ (1 / 2 - h))
    rwa [mul_zero] at h0
  -- a band whose points are within `min ρ ρ²` of the singular point
  obtain ⟨l, ⟨w, hw1, hQ, hX, hPw⟩, hl1, hlt⟩ := (hP.and_eventually
    ((eventually_ge_atTop 1).and
      (htend.eventually (gt_mem_nhds (lt_min hρ (pow_pos hρ 2)))))).exists
  have hdist := (ForceGevrey.norm_sub_singular_le_pow hh hh1 hw1 hXb hl1 hQ hX).trans_lt hlt
  have ht : |w.1 - 1| < ρ ^ 2 := (Real.norm_eq_abs _).symm.trans_lt
    (((norm_fst_le (w - ((1 : ℝ), (0 : ℝ^3)))).trans_lt hdist).trans_le (min_le_right _ _))
  have hx : ‖w.2 - 0‖ < ρ :=
    ((norm_snd_le (w - ((1 : ℝ), (0 : ℝ^3)))).trans_lt hdist).trans_le (min_le_left _ _)
  refine ⟨l, w, ⟨⟨?_, hw1⟩, ?_⟩, hPw⟩
  · change 1 - ρ ^ 2 < w.1
    linarith [(abs_lt.1 ht).1]
  · rw [Metric.mem_ball, dist_eq_norm]
    exact hx

end NavierStokes.ForceCurl
