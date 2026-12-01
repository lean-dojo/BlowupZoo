/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
import NavierStokes.R3.Theorem
import NavierStokes.Relax.Scaling
import Questions.NavierStokes

/-!
# The laws of the viscosity and of the singular time for the infimum of the norm of a blowup force

## Motivation

How small can the force of a blowup be, as a function of the viscosity and of the singular time?
This is a part of the questions `force` and `unforced` (both from Hou's second question; thought
experiments `force-size` and `relax`). Theorem 1.1 gives, for every viscosity `ν > 0`, a smooth
force of compact support and a flow from rest that is smooth for `0 ≤ t < 1` and has unbounded
speed as `t ↑ 1`. The module takes the infimum of a mixed Lebesgue norm of the force over the
whole class of such flows, at a viscosity `ν` and a singular time `T`, and proves its exact
dependence on `ν` and `T`. So the one number at `ν = T = 1` determines the infimum at every
viscosity and every singular time, and a lower bound of the scaling form for the force is the
positivity of that number.

## The idea

The equations have two scaling symmetries, and each of them maps the class of the flows with
blowup at one pair of a viscosity and a singular time onto the class at another pair. For
`a > 0` the spatial rescaling `u ↦ a u (t, x / a)`, `p ↦ a² p (t, x / a)`, `f ↦ a f (t, x / a)`
takes a flow of the class at viscosity `μ` to a flow of the class at viscosity `a² μ`, and the
rescaling by `1 / a` is its inverse. So the forces of the class at viscosity `a² μ` are exactly
the rescaled forces of the class at viscosity `μ`. The rescaling does not touch the time, and it
multiplies the mixed norm of every field by `a ^ (1 + 3 / q)`. So the two infima differ by this
factor. For `l > 0` the parabolic dilation `f ↦ l³ f (l² t, l x)` keeps the viscosity. It maps
the class with singular time `T` onto the class with singular time `T / l²`, and it multiplies
the mixed norm over all times by `l ^ (3 - 2 / p - 3 / q)`. The two laws have one proof: the
infimum over the image of a class under a map that multiplies the norm by a constant is that
constant times the infimum over the class. The proof is elementary. It is trivial once the
definitions are right, and it uses nothing about the flows of the class except these symmetries.

In Lean a field `f` is a blowup force at viscosity `ν` (`IsBlowupForce ν f`) if it is the force
of some flow with the properties of Theorem 1.1: there are a velocity `u`, a pressure `p` and a
compact set `K` with `NavierStokesR3.ProblemStatement.CandidateProperties ν u p f K`. The
singular time is one. The infimum over all blowup forces at viscosity `ν` is

`threshold ν p q = ⨅ f, ⨅ (_ : IsBlowupForce ν f), mixedNorm p q f`,

where `MeasureTheory.mixedNorm p q f` is the norm of `f` in `L^p_t L^q_x` (the iterated `eLpNorm`,
with values in `[0, ∞]`). Its exact dependence on the viscosity, for every `ν > 0` and all
exponents `p`, `q` in `[0, ∞]`, with the conventions for the exponents `0` and `∞` stated under
"What stays open", is

`threshold ν p q = ν ^ (1/2 + 3 / (2 q)) * threshold 1 p q`

(`threshold_eq`). The factor does not depend on `p`. On the critical line `2 / p + 3 / q = 3` it
is `ν ^ (2 - 1 / p)`: it is `ν` for `L^1_t L^3_x` and `ν ^ (3/2)` for `L^2_t L^{3/2}_x`. The law
is the symmetry (10.22) of the paper, applied to the class of all flows of Theorem 1.1 with
singular time one and not to one flow; (10.22) is the case `a = √ν`, `μ = 1`. The steps are
`isBlowupForce_iff_exists_rescale` (the blowup forces at viscosity `a² μ` are exactly the
rescaled blowup forces at viscosity `μ`), `mixedNorm_rescale_inv` (the factor of the norm) and
`threshold_sq_mul` (the two infima differ by this factor).

The threshold has a fourth argument, a measure `τ` on the time axis, with the Lebesgue measure as
default: `threshold ν p q τ` is the infimum of `mixedNorm p q f τ volume`. With
`τ = volume.restrict (Set.Ioo 0 1)` it is the infimum of the norms over the times before the
singular time. The law of the viscosity holds for every measure `τ`, because the rescaling does
not touch the time.

The singular time is a second parameter. `IsBlowupForceAt ν T f` says that `f` is the force of a
flow with the properties `NavierStokesR3.BlowupAt ν T`, which are the properties of Theorem 1.1
with the singular time `T` in place of one, and `thresholdAt ν T p q τ` is the infimum of the
mixed norm over this class. For `T = 1` these are `IsBlowupForce ν f` and `threshold ν p q τ`
(`isBlowupForceAt_one_iff`, `thresholdAt_one`). The parabolic dilation `f ↦ l³ f (l² t, l x)`,
`l > 0`, maps the class at viscosity `ν` with singular time `T` onto the class at the same
viscosity with singular time `T / l²` (`isBlowupForceAt_iff_exists_dilate`), and it multiplies the
mixed norm over all times by `l ^ scalingExponent p q`, where
`NavierStokesR3.scalingExponent p q = 3 - 2 / p - 3 / q`. So the infimum at the singular time
`T / l²` is `l ^ scalingExponent p q` times the infimum at the singular time `T`
(`thresholdAt_dilate`, stated for the norms over a measurable set of times; the whole time axis
gives the norms over all times), and with the law of the viscosity, for all `ν > 0` and `T > 0`,

`thresholdAt ν T p q = ν ^ (1/2 + 3 / (2 q)) * T ^ (-(3 - 2 / p - 3 / q) / 2) * threshold 1 p q`

(`thresholdAt_eq`). So the one number `threshold 1 p q` determines the infimum at every viscosity
and every singular time. The dilation changes the time, so this law is for the norms over all
times, or over a measurable set of times that is scaled with `T` (`thresholdAt_restrict_eq`); the
case of the times before the singular time, `(0, T)` on the left and `(0, 1)` on the right, is
`thresholdAt_Ioo_eq`. On the critical line the infimum does not depend on `T`
(`thresholdAt_critical`). For `L^2_t L^2_x` the factor is `ν ^ (5/4) * T ^ (-1/4)`
(`thresholdAt_two_two`).

## Main results

All in the namespace `NavierStokes.Experiments.ViscosityLaw`. All statements are about the
whole class: the infimum is over every blowup force, and the laws hold for all exponents, every
`ν > 0`, every `T > 0` and, for the law of the viscosity, every `τ`.

* **definition** `NavierStokes.Experiments.ViscosityLaw.IsBlowupForce`: `IsBlowupForce ν f` says
  that `f` is the force of a flow with the properties of Theorem 1.1 at viscosity `ν`, with
  singular time one.
* **definition** `NavierStokes.Experiments.ViscosityLaw.threshold`: `threshold ν p q τ` is the
  infimum of `mixedNorm p q f τ volume` over all blowup forces `f` at viscosity `ν`, with values
  in `[0, ∞]`; `τ` defaults to `volume`.
* **definition** `NavierStokes.Experiments.ViscosityLaw.IsBlowupForceAt`,
  `NavierStokes.Experiments.ViscosityLaw.thresholdAt`: `IsBlowupForceAt ν T f` and
  `thresholdAt ν T p q τ` are the same with the singular time `T`
  (`NavierStokesR3.BlowupAt ν T`); the case `T = 1` is `IsBlowupForce ν f`, `threshold ν p q τ`.
* **all** `NavierStokes.Experiments.ViscosityLaw.threshold_eq`: the law of the viscosity. For
  every `ν > 0`, all exponents `p`, `q` in `[0, ∞]` and every measure `τ` on the time axis,
  `threshold ν p q τ = ν ^ (1/2 + 3 / (2 q)) * threshold 1 p q τ`.
* **all** `NavierStokes.Experiments.ViscosityLaw.thresholdAt_eq`: the law of the viscosity and
  of the singular time. For all `ν > 0`, `T > 0` and all exponents `p`, `q` in `[0, ∞]`, for the
  norms over all times, `thresholdAt ν T p q` is
  `ν ^ (1/2 + 3 / (2 q)) * T ^ (-(3 - 2 / p - 3 / q) / 2) * threshold 1 p q`. The identity is in
  `[0, ∞]`.
* **all** `NavierStokes.Experiments.ViscosityLaw.thresholdAt_two_two`: for all `ν > 0` and
  `T > 0`, for the norms of `L^2_t L^2_x` over all times,
  `thresholdAt ν T 2 2 = ν ^ (5/4) * T ^ (-1/4) * threshold 1 2 2`.
* **all** `NavierStokes.Experiments.ViscosityLaw.exists_le_thresholdAt_two_two_iff`: there is
  `c > 0` with `c * ν ^ (5/4) * T ^ (-1/4) ≤ thresholdAt ν T 2 2` for all `ν > 0` and `T > 0` if
  and only if `0 < threshold 1 2 2`. So for the norms over all times a lower bound
  `c ν ^ (5/4) T ^ (-1/4)` for the norm of `L^2_t L^2_x` of every such force, for all `ν > 0`
  and `T > 0`, holds for some `c > 0` if and only if the one number `threshold 1 2 2` is
  positive. Neither side is proved in this module.
* **all** `NavierStokes.Experiments.ViscosityLaw.threshold_critical`: on the critical line,
  that is if `scalingExponent p q = 0`, for every `ν > 0` and every measure `τ` on the time
  axis, `threshold ν p q τ = ν ^ (2 - 1 / p) * threshold 1 p q τ`.
* **construction** `NavierStokes.Experiments.ViscosityLaw.threshold_supercritical`: above the
  critical line, that is for `NavierStokesR3.scalingExponent p q < 0`, for every `ν > 0` and
  every measure `τ ≤ volume` on the time axis, `threshold ν p q τ = 0`. There the law of the
  viscosity reads `0 = 0`.
* **construction** `NavierStokes.Experiments.ViscosityLaw.threshold_lt_top`: for every `ν > 0`, all
  exponents and every measure `τ` on the time axis that is finite on compact sets,
  `threshold ν p q τ < ∞`.

## Relations

* Used from the earlier folders: `NavierStokesR3.breakdown` (for `ν > 0` there is a blowup
  force); the spatial rescaling `NavierStokesR3.ViscosityScaling.rescale` and the dilation
  `NavierStokesR3.dilate`, with `NavierStokesR3.blowupAt_dilate`,
  `NavierStokesR3.mixedNorm_parabolic_restrict`, `NavierStokesR3.scalingExponent`,
  `NavierStokesR3.exists_blowupAt`, `NavierStokesR3.mixedNorm_Ioo_pos` and
  `NavierStokesR3.exists_small_force_supercritical` (`NavierStokes/Relax/Scaling.lean`);
  `MeasureTheory.mixedNorm` (`NavierStokes/Relax/MixedNorm.lean`);
  `NavierStokesR3.ProblemStatement.CandidateProperties.no_global_solution`.
* Inside the module, the class: `exists_isBlowupForce`, `IsBlowupForce.no_global_solution`: for
  `ν > 0` there is a blowup force at viscosity `ν`, and no blowup force at viscosity `ν` has a
  global smooth solution of bounded energy from rest. `isBlowupForce_rescale_iff`,
  `isBlowupForce_iff_exists_rescale`: for `a > 0` and every real `μ`, `rescale a a⁻¹ f` is a
  blowup force at viscosity `a² μ` exactly when `f` is one at viscosity `μ`, and every blowup
  force at viscosity `a² μ` is of this form. `isBlowupForce_iff_exists_scaledVelocity` is the
  case `a = √ν`, `μ = 1`, with `scaledVelocity ν f` the field `√ν f (t, x / √ν)`.
  `mixedNorm_rescale_measure`, `mixedNorm_rescale_inv`: the mixed norm of a rescaled field, for
  every measure on the time axis. `IsBlowupForce.mixedNorm_Ioo_pos`: every blowup force at a
  viscosity `ν ≥ 0` has positive mixed norms over the time interval `(0, 1)`, for nonzero
  exponents.
* Inside the module, the law of the viscosity: `threshold_le`, `le_threshold_iff`: the threshold
  is the greatest lower bound of the norms of the blowup forces at viscosity `ν`, and
  `threshold_mono`: it is monotone in `τ`. `threshold_sq_mul`:
  `threshold (a ^ 2 * μ) p q τ = a ^ (1 + 3 / q) * threshold μ p q τ` for `a > 0`, every real
  `μ`, all exponents and every `τ`. `threshold_eq_mul`: for `ν > 0` and `μ > 0`,
  `threshold ν p q τ = (ν / μ) ^ (1/2 + 3 / (2 q)) * threshold μ p q τ`; it is `threshold_sq_mul`
  for `a = √(ν / μ)`, and `threshold_eq` is its case `μ = 1`. `threshold_critical` is
  `threshold_eq` with `exponent_critical` (if `scalingExponent p q = 0`, then
  `1/2 + 3 / (2 q) = 2 - 1 / p`); `threshold_one_three` and `threshold_two_three_halves` are
  its cases with the factors `ν` and `ν ^ (3/2)`.
* Inside the module, the singular time: `isBlowupForceAt_one_iff`, `thresholdAt_one`: the class
  and the threshold with singular time one are those of Theorem 1.1. `isBlowupForceAt_dilate`,
  `isBlowupForceAt_iff_exists_dilate`: for `l > 0`, the blowup forces at viscosity `ν` with
  singular time `T / l²` are exactly the fields `dilate (l ^ 3) l f` with `f` a blowup force at
  viscosity `ν` with singular time `T`. `mixedNorm_dilate_force_restrict`: the mixed norm of the
  dilated force over the times `t` with `l² t ∈ s`, for every measurable set `s` of times.
  `le_thresholdAt_iff`: `thresholdAt ν T p q τ` is the greatest lower bound of the norms of the
  blowup forces at viscosity `ν` with singular time `T`. `thresholdAt_dilate`: for `l > 0`, the
  infimum at singular time `T / l²` of the norms over the times `t` with `l² t ∈ s` is
  `l ^ scalingExponent p q` times the infimum at singular time `T` of the norms over the times
  in `s`. `thresholdAt_restrict_eq_mul_threshold`, `thresholdAt_eq_mul_threshold`,
  `thresholdAt_Ioo_eq_mul_threshold`: for `T > 0`,
  `thresholdAt ν T p q = T ^ (-(scalingExponent p q) / 2) * threshold ν p q`, over a set of
  times scaled with `T`, over all times, and before the singular time; they are
  `thresholdAt_dilate` for `l = T ^ (-1/2)`. `thresholdAt_restrict_eq`, `thresholdAt_eq`,
  `thresholdAt_Ioo_eq`: the law in `ν` and `T`, in the same three forms, from these and
  `threshold_eq`. `thresholdAt_critical`: if `scalingExponent p q = 0`, then
  `thresholdAt ν T p q = threshold ν p q` for every `T > 0`. `thresholdAt_two_two`,
  `thresholdAt_Ioo_two_two`: the factor `ν ^ (5/4) * T ^ (-1/4)` of `L^2_t L^2_x`, over all
  times and before the singular time; they are the case `p = q = 2` of `thresholdAt_eq` and
  `thresholdAt_Ioo_eq`.
* Inside the module, lower bounds: `exists_le_thresholdAt_iff`,
  `exists_le_thresholdAt_two_two_iff`, `exists_le_thresholdAt_Ioo_two_two_iff`: a lower bound of
  the scaling form with some `c > 0`, for all `ν > 0` and `T > 0`, is equivalent to the
  positivity of the infimum at viscosity one and singular time one over the same normalized set
  of times: `threshold 1 p q` for the norms over all times,
  `threshold 1 p q (volume.restrict (Set.Ioo 0 1))` for the norms over `(0, T)`. They follow from
  the laws and `threshold_lt_top`. For the norms before the singular time the number is a second
  one; it is not shown whether it equals the number for the norms over all times.
* Used later: `NavierStokes/Experiments/InfimumBound.lean` proves that both numbers for
  `L^2_t L^2_x` are at least `1/√6`, from the lower bound of the folder `NavierStokes/Regularity`
  for every flow (`NavierStokesR3.Regularity.blowupAt_forceL2Sq_gt`), which is not imported
  here: `NavierStokes.Experiments.InfimumBound.threshold_pos` and `threshold_Ioo_pos` are the
  right sides of the two equivalences for `L^2_t L^2_x`, and
  `NavierStokes.Experiments.InfimumBound.thresholdAt_two_two_mem` uses `thresholdAt_two_two`.
  `NavierStokes.Experiments.Relations.exists_le_thresholdAt_two_two` states the left side, and
  `NavierStokes.Experiments.Relations.not_exists_le_thresholdAt_of_supercritical` states that
  above the critical line no lower bound of the scaling form holds
  (`exists_le_thresholdAt_iff` with `threshold_supercritical`).
  `NavierStokes/Experiments/NormBridge.lean` writes the norms of `L^2_t L^2_x` and
  `L^1_t L^2_x` of this module as integrals.

## What stays open

For no exponents, no viscosity `ν > 0` and no singular time `T > 0` does this file prove that the
threshold is positive. For `L^2_t L^2_x` it is positive
(`NavierStokes/Experiments/InfimumBound.lean`); for the other exponents on or below the critical
line this is not proved anywhere in the library. The laws are identities in `[0, ∞]`. Above the
critical line both sides are zero. On the critical line and for subcritical exponents
(`scalingExponent p q ≥ 0`) this file proves only the laws and finiteness, so the laws say how a
positive threshold depends on `ν` and `T` only if `threshold 1 p q` is positive there. By the
laws, a lower bound for the threshold at one viscosity and one singular time gives a lower bound
at every viscosity and every singular time, with the factor of the laws.

Every blowup force at a viscosity `ν ≥ 0` has positive norms over the time interval `(0, 1)` when
both exponents are nonzero (`IsBlowupForce.mixedNorm_Ioo_pos`); this does not bound the infimum
from below. For the norms
over all times, positivity would follow from a theorem of this kind: every smooth force with
compact support in positive time whose norm is below some `c > 0` has a global smooth solution of
bounded energy from rest. Then `IsBlowupForce.no_global_solution` shows that every blowup force
has norm at least `c`. This library has no such theorem. The module docstring of
`NavierStokes.Relax.Scaling` describes a lower bound on paper, `c ν ^ (3/2)` for the norm of
`L^2(0, 1; L^{3/2})` of the force of every flow of the class; it is not formalized. Its power of
`ν` is the power of the law here for these exponents.

Nothing is proved about Sobolev norms `H^s` of the force. The law of the singular time is for the
Lebesgue measure on sets of times that are scaled with `T`, not for an arbitrary measure on the
time axis, because the dilation changes the time. The law of the viscosity at a singular time
other than one is stated only in this form (`thresholdAt_restrict_eq`). It is not proved that
the infimum is attained, or that the infimum over all times equals the infimum over the times
before the singular time; `threshold_mono` gives one inequality.

The exponent `1/2 + 3 / (2 * q.toReal)` is `1/2` for `q = ∞` and for `q = 0`, because
`q.toReal = 0` there and `x / 0 = 0` in `ℝ`. For `q = ∞` this is the factor `ν ^ (1/2)` of the
supremum norm in space. In the same way the power of `T` is `-(scalingExponent p q) / 2` with
`scalingExponent p q = 3 - 2 / p.toReal - 3 / q.toReal`, where the term of an exponent `∞` or `0`
is absent: it is `-3/2` for `p = q = ∞`, the supremum norm. At exponent `0`, `eLpNorm` of an
almost everywhere strongly measurable function is `0`. So the cases `p = 0` and `q = 0` carry no
information; they are not excluded because the laws hold there as well.

## Implementation notes

This file uses `rescale_candidate` of `NavierStokes.R3.Scaling.Viscosity` (the rescaled flow is in
the class), `eLpNorm_const_mul_of_ne_top` of `NavierStokes.Relax.MixedNorm` (a finite constant
factor comes out of `eLpNorm`), and `abs_cube_mul_rpow`, `dilate_inv_dilate` of
`NavierStokes.Relax.Scaling` (the factor `l ^ scalingExponent p q`; the dilation by `1 / l` undoes
the dilation by `l`). `mixedNorm_rescale_measure` is the law of the mixed norm under the spatial
rescaling of Section 10.4 for an arbitrary measure on the time axis.
`mixedNorm_dilate_force_restrict` has
`NavierStokesR3.mixedNorm_dilate_force` and `NavierStokesR3.mixedNorm_dilate_force_restrict_Iio`
as its cases `s = univ` and `s = Iio T`. The two laws have one proof: the infimum over the image
of a class under a map that multiplies the norm by a constant (`iInf_eq_mul_iInf`, private).

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Theorem 1.1; the proof of Theorem 1.1 in Section 10.4: the rescaling (10.22).
-/

noncomputable section

namespace NavierStokes.Experiments.ViscosityLaw

open Set MeasureTheory
open scoped ENNReal
open NavierStokesR3 NavierStokesR3.ProblemStatement NavierStokesR3.ViscosityScaling

/-! ## Blowup forces -/

/-- A blowup force at viscosity `ν`: the field `f` is the force of a flow with the properties of
Theorem 1.1 at viscosity `ν`. That is, there are a velocity `u`, a pressure `p` and a set `K` with
`CandidateProperties ν u p f K`: `u` and `p` are smooth for `0 ≤ t < 1` with spatial supports in
the compact set `K`, `f` is smooth on space-time with compact support in positive time, `u`
vanishes at time zero, is divergence free and solves the Navier–Stokes equations at viscosity `ν`
with the force `f` for `0 < t < 1`, the kinetic energy is bounded on `[0, 1)`, and the speed is
unbounded as `t ↑ 1`. The singular time is one. The equations see `f` only for `0 < t < 1`: at
later times `f` is only smooth with compact support. -/
def IsBlowupForce (ν : ℝ) (f : VelocityField) : Prop :=
  ∃ u : VelocityField, ∃ p : PressureField, ∃ K : Set Space, CandidateProperties ν u p f K

/-- Theorem 1.1: for every viscosity `ν > 0` there is a blowup force at viscosity `ν`. -/
theorem exists_isBlowupForce {ν : ℝ} (hν : 0 < ν) : ∃ f : VelocityField, IsBlowupForce ν f := by
  obtain ⟨u, p, f, K, hc, -⟩ := breakdown ν hν
  exact ⟨f, u, p, K, hc⟩

/-- For `ν > 0`, a blowup force at viscosity `ν` has no global smooth solution of uniformly
bounded kinetic energy from rest at viscosity `ν`. This is
`CandidateProperties.no_global_solution` of `NavierStokes.Robustness.Breakdown`, for every force
of the class. -/
theorem IsBlowupForce.no_global_solution {ν : ℝ} {f : VelocityField} (hf : IsBlowupForce ν f)
    (hν : 0 < ν) : ¬ Nonempty (GlobalFiniteEnergySolution ν f) := by
  obtain ⟨u, p, K, hc⟩ := hf
  exact hc.no_global_solution hν

/-! ## The rescaling maps the class at viscosity `μ` onto the class at viscosity `a² μ` -/

/-- The rescaling by `1 / a` undoes the rescaling by `a`: for every `a ≠ 0` and every map `g` from
space-time to a type on which the reals act, `rescale a⁻¹ a (rescale a a⁻¹ g) = g`. Here
`rescale a b g` is the field `(t, x) ↦ a • g (t, b • x)`. -/
theorem rescale_inv_rescale {V : Type*} [MulAction ℝ V] {a : ℝ} (ha : a ≠ 0)
    (g : SpaceTime → V) : rescale a⁻¹ a (rescale a a⁻¹ g) = g := by
  funext z
  simp [rescale, smul_smul, ha]

/-- **The rescaling keeps the class.** If `f` is a blowup force at viscosity `μ` and `a > 0`, then
`rescale a a⁻¹ f`, the field `(t, x) ↦ a • f (t, x / a)`, is a blowup force at viscosity `a² μ`.
Its flow is the rescaled flow `a u (t, x / a)`, `a² p (t, x / a)`, with the compact set `a K`.
This holds for every real `μ`. -/
theorem isBlowupForce_rescale {μ : ℝ} {f : VelocityField} (hf : IsBlowupForce μ f) {a : ℝ}
    (ha : 0 < a) : IsBlowupForce (a ^ 2 * μ) (rescale a a⁻¹ f) := by
  obtain ⟨u, p, K, hc⟩ := hf
  exact ⟨_, _, _, rescale_candidate hc ha⟩

/-- **The rescaling is a bijection of the classes.** For every `a > 0`, every real `μ` and every
field `f`, the field `rescale a a⁻¹ f` is a blowup force at viscosity `a² μ` if and only if `f` is
a blowup force at viscosity `μ`. -/
theorem isBlowupForce_rescale_iff {μ a : ℝ} (ha : 0 < a) {f : VelocityField} :
    IsBlowupForce (a ^ 2 * μ) (rescale a a⁻¹ f) ↔ IsBlowupForce μ f := by
  refine ⟨fun h ↦ ?_, fun h ↦ isBlowupForce_rescale h ha⟩
  have hμ : a⁻¹ ^ 2 * (a ^ 2 * μ) = μ := by
    rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ ha.ne', one_pow, one_mul]
  have h1 := isBlowupForce_rescale h (inv_pos.2 ha)
  rw [hμ, inv_inv, rescale_inv_rescale ha.ne'] at h1
  exact h1

/-- **Every blowup force at viscosity `a² μ` is a rescaled blowup force at viscosity `μ`.** For
every `a > 0`, every real `μ` and every field `g`: `g` is a blowup force at viscosity `a² μ` if
and only if `g = rescale a a⁻¹ f` for some blowup force `f` at viscosity `μ`. The field `f` is
`rescale a⁻¹ a g`, the inverse rescaling of `g`. -/
theorem isBlowupForce_iff_exists_rescale {μ a : ℝ} (ha : 0 < a) {g : VelocityField} :
    IsBlowupForce (a ^ 2 * μ) g ↔
      ∃ f : VelocityField, IsBlowupForce μ f ∧ rescale a a⁻¹ f = g := by
  have hg : rescale a a⁻¹ (rescale a⁻¹ a g) = g := by
    simpa only [inv_inv] using rescale_inv_rescale (inv_ne_zero ha.ne') g
  refine ⟨fun h ↦ ⟨rescale a⁻¹ a g, ?_, hg⟩, ?_⟩
  · rw [← hg] at h
    exact (isBlowupForce_rescale_iff ha).1 h
  · rintro ⟨f, hf, rfl⟩
    exact isBlowupForce_rescale hf ha

/-- For every `ν > 0` and every field `g`: `g` is a blowup force at viscosity `ν` if and only if
`g = scaledVelocity ν f` for some blowup force `f` at viscosity one. So the blowup forces at
viscosity `ν` are exactly the fields `√ν f (t, x / √ν)` with `f` a blowup force at viscosity one.
This is `isBlowupForce_iff_exists_rescale` for `a = √ν` and `μ = 1`. -/
theorem isBlowupForce_iff_exists_scaledVelocity {ν : ℝ} (hν : 0 < ν) {g : VelocityField} :
    IsBlowupForce ν g ↔ ∃ f : VelocityField, IsBlowupForce 1 f ∧ scaledVelocity ν f = g := by
  have h := isBlowupForce_iff_exists_rescale (μ := 1) (Real.sqrt_pos.2 hν) (g := g)
  rw [Real.sq_sqrt hν.le, mul_one] at h
  exact h

/-! ## The mixed norm of a rescaled field, for every measure on the time axis -/

section Norms

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The mixed norm under the spatial rescaling, for every measure on the time axis: for every
field `g` on space-time with values in a real normed space, every real `a`, every `b ≠ 0`, all
exponents `p`, `q` in `[0, ∞]` and every measure `τ` on `ℝ`,
`mixedNorm p q (rescale a b g) τ volume = |a| |b| ^ (-3 / q) * mixedNorm p q g τ volume`.
No measurability of `g` is assumed. -/
theorem mixedNorm_rescale_measure (a : ℝ) {b : ℝ} (hb : b ≠ 0) (g : SpaceTime → F)
    (p q : ℝ≥0∞) (τ : Measure ℝ) :
    mixedNorm p q (rescale a b g) τ volume =
      ENNReal.ofReal (|a| * |b| ^ (-3 / q.toReal)) * mixedNorm p q g τ volume := by
  have hfin : Module.finrank ℝ Space = 3 := by simp
  have hin (t : ℝ) : eLpNorm (fun x : Space ↦ rescale a b g (t, x)) q volume =
      ENNReal.ofReal (|a| * |b| ^ (-3 / q.toReal)) *
        eLpNorm (fun x : Space ↦ g (t, x)) q volume := by
    have h1 := eLpNorm_comp_smul_add (volume : Measure Space) hb 0 (fun x ↦ g (t, x)) q
    simp only [add_zero, hfin, Nat.cast_ofNat] at h1
    have h2 : (fun x : Space ↦ rescale a b g (t, x)) = a • fun x : Space ↦ g (t, b • x) := rfl
    rw [h2, eLpNorm_const_smul, h1, Real.eNorm_eq_ofReal_abs, ← mul_assoc,
      ← ENNReal.ofReal_mul (abs_nonneg a)]
  rw [mixedNorm, funext hin, mixedNorm]
  exact eLpNorm_const_mul_of_ne_top ENNReal.ofReal_ne_top _ p τ

/-- **The mixed norm under the rescaling that changes the viscosity.** For every field `g` on
space-time with values in a real normed space, every `a > 0`, all exponents `p`, `q` in `[0, ∞]`
and every measure `τ` on the time axis, the field `(t, x) ↦ a • g (t, x / a)` satisfies
`mixedNorm p q (rescale a a⁻¹ g) τ volume = a ^ (1 + 3 / q) * mixedNorm p q g τ volume`.
The exponent is `1 + 3 / q.toReal`, which is `1` for `q = ∞` and for `q = 0`. -/
theorem mixedNorm_rescale_inv {a : ℝ} (ha : 0 < a) (g : SpaceTime → F) (p q : ℝ≥0∞)
    (τ : Measure ℝ) :
    mixedNorm p q (rescale a a⁻¹ g) τ volume =
      ENNReal.ofReal (a ^ (1 + 3 / q.toReal)) * mixedNorm p q g τ volume := by
  have h1 : a⁻¹ ^ (-3 / q.toReal) = a ^ (3 / q.toReal) := by
    rw [Real.inv_rpow ha.le, ← Real.rpow_neg ha.le]
    congr 1
    ring
  rw [mixedNorm_rescale_measure a (inv_ne_zero ha.ne'), abs_of_pos ha,
    abs_of_pos (inv_pos.2 ha), h1, Real.rpow_add ha, Real.rpow_one]

end Norms

/-! ## The threshold -/

/-- The threshold at viscosity `ν` for the exponents `p`, `q`: the infimum of the mixed norm
`mixedNorm p q f τ volume` over all blowup forces `f` at viscosity `ν`, with values in `[0, ∞]`.
The measure `τ` on the time axis defaults to the Lebesgue measure, so `threshold ν p q` is the
infimum of the norms of `L^p_t L^q_x` over all times, and
`threshold ν p q (volume.restrict (Set.Ioo 0 1))` is the infimum of the norms over the times
before the singular time. If there is no blowup force at viscosity `ν`, the value is `∞`. For
`ν > 0` there are blowup forces
(`exists_isBlowupForce`). This file does not prove that the threshold is positive;
`NavierStokes/Experiments/InfimumBound.lean` proves it for `p = q = 2` and `ν > 0`, for the norms
before the singular time and over all times. The name is short for this infimum over the class of
Theorem 1.1; it is not a threshold of regularity: nothing here says that a force with a smaller
norm has a global solution. -/
def threshold (ν : ℝ) (p q : ℝ≥0∞) (τ : Measure ℝ := volume) : ℝ≥0∞ :=
  ⨅ f : VelocityField, ⨅ _ : IsBlowupForce ν f, mixedNorm p q f τ volume

/-- The threshold is a lower bound for the norm of every blowup force: if `f` is a blowup force
at viscosity `ν`, then `threshold ν p q τ ≤ mixedNorm p q f τ volume`, for all exponents and
every measure `τ` on the time axis. -/
theorem threshold_le {ν : ℝ} {f : VelocityField} (hf : IsBlowupForce ν f) (p q : ℝ≥0∞)
    (τ : Measure ℝ) : threshold ν p q τ ≤ mixedNorm p q f τ volume :=
  iInf₂_le f hf

/-- The threshold is the greatest lower bound: `c ≤ threshold ν p q τ` if and only if
`c ≤ mixedNorm p q f τ volume` for every blowup force `f` at viscosity `ν`. -/
theorem le_threshold_iff {ν : ℝ} {p q : ℝ≥0∞} {τ : Measure ℝ} {c : ℝ≥0∞} :
    c ≤ threshold ν p q τ ↔
      ∀ f : VelocityField, IsBlowupForce ν f → c ≤ mixedNorm p q f τ volume :=
  le_iInf₂_iff

/-- The threshold is monotone in the measure on the time axis: if `τ ≤ τ'`, then
`threshold ν p q τ ≤ threshold ν p q τ'`. In particular the threshold for the norms over a set of
times, `τ = volume.restrict s`, is at most the threshold for the norms over all times. -/
theorem threshold_mono {ν : ℝ} (p q : ℝ≥0∞) {τ τ' : Measure ℝ} (h : τ ≤ τ') :
    threshold ν p q τ ≤ threshold ν p q τ' :=
  iInf₂_mono fun _ _ ↦ eLpNorm_mono_measure _ h

/-! ## The law of the viscosity -/

/-- The infimum over the image of a class under a map that multiplies the functional by a
constant. If the members of `B` are exactly the images under `Φ` of the members of `A`, and
`M (Φ x) = c * N x` for every member `x` of `A`, with `c ≠ 0` and `c ≠ ∞`, then the infimum of
`M` over `B` is `c` times the infimum of `N` over `A`. The law of the viscosity
(`threshold_sq_mul`) and the law of the singular time (`thresholdAt_dilate`) are cases. -/
private theorem iInf_eq_mul_iInf {α β : Type*} {A : α → Prop} {B : β → Prop} {N : α → ℝ≥0∞}
    {M : β → ℝ≥0∞} {c : ℝ≥0∞} (hc0 : c ≠ 0) (hc : c ≠ ∞) (Φ : α → β)
    (hB : ∀ y, B y ↔ ∃ x, A x ∧ Φ x = y) (hM : ∀ x, A x → M (Φ x) = c * N x) :
    ⨅ y, ⨅ _ : B y, M y = c * ⨅ x, ⨅ _ : A x, N x := by
  simp only [ENNReal.mul_iInf_of_ne hc0 hc]
  refine le_antisymm (le_iInf₂ fun x hx ↦ ?_) (le_iInf₂ fun y hy ↦ ?_)
  · rw [← hM x hx]
    exact iInf₂_le (Φ x) ((hB (Φ x)).2 ⟨x, hx, rfl⟩)
  · obtain ⟨x, hx, rfl⟩ := (hB y).1 hy
    rw [hM x hx]
    exact iInf₂_le x hx

/-- **The law of the threshold under the rescaling.** For every `a > 0`, every real `μ`, all
exponents `p`, `q` in `[0, ∞]` and every measure `τ` on the time axis,
`threshold (a ^ 2 * μ) p q τ = a ^ (1 + 3 / q) * threshold μ p q τ`.
The exponent is `1 + 3 / q.toReal`, which is `1` for `q = ∞` and for `q = 0`. The reason: the
blowup forces at viscosity `a² μ` are exactly the fields `rescale a a⁻¹ f` with `f` a blowup force
at viscosity `μ` (`isBlowupForce_iff_exists_rescale`), and the rescaling multiplies the mixed norm
by this factor (`mixedNorm_rescale_inv`). If there is no blowup force at viscosity `μ`, both
sides are `∞`. -/
theorem threshold_sq_mul {a : ℝ} (ha : 0 < a) (μ : ℝ) (p q : ℝ≥0∞) (τ : Measure ℝ) :
    threshold (a ^ 2 * μ) p q τ =
      ENNReal.ofReal (a ^ (1 + 3 / q.toReal)) * threshold μ p q τ :=
  iInf_eq_mul_iInf (ENNReal.ofReal_pos.2 (Real.rpow_pos_of_pos ha _)).ne' ENNReal.ofReal_ne_top
    (rescale a a⁻¹) (fun _ ↦ isBlowupForce_iff_exists_rescale ha)
    fun f _ ↦ mixedNorm_rescale_inv ha f p q τ

/-- For `x ≥ 0`, the power `1 + 3 / Q` of `√x` is the power `1/2 + 3 / (2 Q)` of `x`. -/
private theorem sqrt_rpow {x : ℝ} (hx : 0 ≤ x) (Q : ℝ) :
    Real.sqrt x ^ (1 + 3 / Q) = x ^ (1 / 2 + 3 / (2 * Q)) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hx]
  congr 1
  ring

/-- **The law of the viscosity, for two viscosities.** For all `ν > 0` and `μ > 0`, all exponents
`p`, `q` in `[0, ∞]` and every measure `τ` on the time axis,
`threshold ν p q τ = (ν / μ) ^ (1/2 + 3 / (2 q)) * threshold μ p q τ`.
The exponent is `1 / 2 + 3 / (2 * q.toReal)`, which is `1/2` for `q = ∞` and for `q = 0`. This is
`threshold_sq_mul` for `a = √(ν / μ)`. -/
theorem threshold_eq_mul {ν μ : ℝ} (hν : 0 < ν) (hμ : 0 < μ) (p q : ℝ≥0∞) (τ : Measure ℝ) :
    threshold ν p q τ =
      ENNReal.ofReal ((ν / μ) ^ (1 / 2 + 3 / (2 * q.toReal))) * threshold μ p q τ := by
  have hr : 0 < ν / μ := div_pos hν hμ
  have h := threshold_sq_mul (Real.sqrt_pos.2 hr) μ p q τ
  rw [Real.sq_sqrt hr.le, div_mul_cancel₀ ν hμ.ne', sqrt_rpow hr.le] at h
  exact h

/-- **The law of the viscosity.** For every viscosity `ν > 0`, all exponents `p`, `q` in `[0, ∞]`
and every measure `τ` on the time axis,
`threshold ν p q τ = ν ^ (1/2 + 3 / (2 q)) * threshold 1 p q τ`:
the infimum of the mixed norm over all blowup forces at viscosity `ν` is this power of `ν` times
the infimum at viscosity one. The exponent is `1 / 2 + 3 / (2 * q.toReal)`, which is `1/2` for
`q = ∞` and for `q = 0`; it does not depend on `p`. For `τ = volume` the norms are over all
times, for `τ = volume.restrict (Set.Ioo 0 1)` over the times before the singular time. The
identity is in `[0, ∞]`. Scaling alone does not give positivity;
`NavierStokes/Experiments/InfimumBound.lean` has it for `p = q = 2`.

Why it matters: this is the dependence of the infimum on the viscosity, for every pair of
exponents and every measure on the time axis; `thresholdAt_eq` adds the singular time.
Proof idea: `threshold_eq_mul` with `μ = 1`. The rescaling by `a = √ν` maps the blowup forces at
viscosity one onto those at viscosity `ν` and multiplies the mixed norm by `a ^ (1 + 3 / q)`. -/
theorem threshold_eq {ν : ℝ} (hν : 0 < ν) (p q : ℝ≥0∞) (τ : Measure ℝ) :
    threshold ν p q τ =
      ENNReal.ofReal (ν ^ (1 / 2 + 3 / (2 * q.toReal))) * threshold 1 p q τ := by
  have h := threshold_eq_mul hν one_pos p q τ
  rw [div_one] at h
  exact h

/-! ## The critical line -/

/-- **The exponent on the critical line.** If `scalingExponent p q = 0`, that is
`3 - 2 / p.toReal - 3 / q.toReal = 0`, then `1 / 2 + 3 / (2 * q.toReal) = 2 - 1 / p.toReal`. No
other hypothesis on the exponents is needed: this is algebra in `ℝ` with `x / 0 = 0`. For nonzero
finite exponents the premise is `2 / p + 3 / q = 3`. -/
theorem exponent_critical {p q : ℝ≥0∞} (h : scalingExponent p q = 0) :
    1 / 2 + 3 / (2 * q.toReal) = 2 - 1 / p.toReal := by
  have h1 : 3 / (2 * q.toReal) = 3 / q.toReal / 2 := by ring
  have h2 : 1 / p.toReal = 2 / p.toReal / 2 := by ring
  unfold scalingExponent at h
  rw [h1, h2]
  linarith

/-- **The law of the viscosity on the critical line.** If `scalingExponent p q = 0`, then for
every viscosity `ν > 0` and every measure `τ` on the time axis,
`threshold ν p q τ = ν ^ (2 - 1 / p) * threshold 1 p q τ`.
The exponent is `2 - 1 / p.toReal`, which is `2` for `p = ∞` and for `p = 0`. The premise holds
for `(1, 3)` and for `(2, 3/2)` (`threshold_one_three`, `threshold_two_three_halves`). The
identity is in `[0, ∞]`; on the critical line it is not proved that the two sides are positive.

Why it matters: on the critical line the norm of the force does not change under the parabolic
dilation, so the viscosity is the only parameter of the infimum, and this is its law.
Proof idea: `threshold_eq`, with the exponent rewritten by `exponent_critical`. -/
@[answers force unforced : all]
theorem threshold_critical {ν : ℝ} (hν : 0 < ν) {p q : ℝ≥0∞} (h : scalingExponent p q = 0)
    (τ : Measure ℝ) :
    threshold ν p q τ = ENNReal.ofReal (ν ^ (2 - 1 / p.toReal)) * threshold 1 p q τ := by
  rw [threshold_eq hν, exponent_critical h]

/-- The critical pair `L^1_t L^3_x`: for every viscosity `ν > 0` and every measure `τ` on the
time axis, `threshold ν 1 3 τ = ν * threshold 1 1 3 τ`. -/
theorem threshold_one_three {ν : ℝ} (hν : 0 < ν) (τ : Measure ℝ) :
    threshold ν 1 3 τ = ENNReal.ofReal ν * threshold 1 1 3 τ := by
  have he : (2 : ℝ) - 1 / (1 : ℝ≥0∞).toReal = 1 := by norm_num
  have h := threshold_critical hν scalingExponent_one_three τ
  rw [he, Real.rpow_one] at h
  exact h

/-- The critical pair `L^2_t L^{3/2}_x`: for every viscosity `ν > 0` and every measure `τ` on the
time axis, `threshold ν 2 (3 / 2) τ = ν ^ (3/2) * threshold 1 2 (3 / 2) τ`. -/
theorem threshold_two_three_halves {ν : ℝ} (hν : 0 < ν) (τ : Measure ℝ) :
    threshold ν 2 (3 / 2) τ = ENNReal.ofReal (ν ^ (3 / 2 : ℝ)) * threshold 1 2 (3 / 2) τ := by
  have he : (2 : ℝ) - 1 / (2 : ℝ≥0∞).toReal = 3 / 2 := by norm_num
  have h := threshold_critical hν scalingExponent_two_three_halves τ
  rw [he] at h
  exact h

/-! ## The value of the threshold -/

/-- Every blowup force has finite mixed norms: if `f` is a blowup force at a viscosity `ν`, then
`mixedNorm p q f τ volume < ∞` for all exponents `p`, `q` in `[0, ∞]` and every measure `τ` on the
time axis that is finite on compact sets. The reason: `f` is continuous with compact support. -/
theorem IsBlowupForce.mixedNorm_lt_top {ν : ℝ} {f : VelocityField} (hf : IsBlowupForce ν f)
    (p q : ℝ≥0∞) (τ : Measure ℝ) [IsFiniteMeasureOnCompacts τ] :
    mixedNorm p q f τ volume < ∞ := by
  obtain ⟨u, P, K, hc⟩ := hf
  exact hc.force_smooth.continuous.mixedNorm_lt_top hc.force_support.1 p q τ volume

/-- **The threshold is finite.** For every viscosity `ν > 0`, all exponents `p`, `q` in `[0, ∞]`
and every measure `τ` on the time axis that is finite on compact sets (the Lebesgue measure and
its restriction to any set), `threshold ν p q τ < ∞`. The reason: there is a blowup force at
viscosity `ν` (Theorem 1.1), and its mixed norms are finite.

Why it matters: the laws are then identities between finite numbers, and the equivalence of a
lower bound of the scaling form with the positivity of the infimum at `ν = T = 1` uses it
(`exists_le_thresholdAt_iff`).
Proof idea: the threshold is at most the norm of the blowup force of `exists_isBlowupForce`
(`threshold_le`), which is finite by `IsBlowupForce.mixedNorm_lt_top`. -/
theorem threshold_lt_top {ν : ℝ} (hν : 0 < ν) (p q : ℝ≥0∞) (τ : Measure ℝ)
    [IsFiniteMeasureOnCompacts τ] : threshold ν p q τ < ∞ := by
  obtain ⟨f, hf⟩ := exists_isBlowupForce hν
  exact (threshold_le hf p q τ).trans_lt (hf.mixedNorm_lt_top p q τ)

/-- **Above the critical line the threshold is zero.** For every viscosity `ν > 0`, all exponents
`p`, `q` in `[0, ∞]` with `scalingExponent p q < 0`, that is `2 / p + 3 / q > 3` for nonzero finite
exponents (for instance `(1, 1)`), and every measure `τ ≤ volume` on the time axis (the Lebesgue
measure and its restriction to any set), `threshold ν p q τ = 0`. The reason: the compressed
copies of a flow of Theorem 1.1 have forces with arbitrarily small norm
(`NavierStokesR3.exists_small_force_supercritical` for the set `{(p, q)}`). A pair with a zero
exponent is allowed
and carries no information.

Why it matters: in the norms above the critical line there is no lower bound for the force of a
blowup. The size of the force in these norms is no obstacle to a blowup.
Proof idea: for the Lebesgue measure the infimum is below every `ε > 0`, by the forces of the
compressed copies. For a measure `τ ≤ volume` the threshold is at most that one
(`threshold_mono`). -/
@[answers force unforced : construction]
theorem threshold_supercritical {ν : ℝ} (hν : 0 < ν) {p q : ℝ≥0∞}
    (h : scalingExponent p q < 0) {τ : Measure ℝ} (hτ : τ ≤ volume) :
    threshold ν p q τ = 0 := by
  have h0 : threshold ν p q volume = 0 := by
    by_contra hne
    obtain ⟨ε, -, hε0, hε⟩ := ENNReal.lt_iff_exists_real_btwn.1 (pos_iff_ne_zero.2 hne)
    obtain ⟨u, P, f, K, hc, -, hf, -⟩ :=
      exists_small_force_supercritical hν {(p, q)}
        (fun pq hpq ↦ by rw [Finset.mem_singleton.1 hpq]; exact h) (ENNReal.ofReal_pos.1 hε0)
    exact lt_irrefl _ ((threshold_le ⟨u, P, K, hc⟩ p q volume).trans_lt
      ((hf (p, q) (Finset.mem_singleton_self _)).trans hε))
  exact nonpos_iff_eq_zero.1 ((threshold_mono p q hτ).trans h0.le)

/-- **Every blowup force has positive norms before the singular time.** If `f` is a blowup force
at a viscosity `ν ≥ 0`, then the mixed norm of `f` over the time interval `(0, 1)` is positive,
for all nonzero exponents `p`, `q` in `(0, ∞]`. This is `NavierStokesR3.mixedNorm_Ioo_pos` for
every force of the class. The positivity of each norm alone gives no positive lower bound for
the infimum over the class; `NavierStokes/Experiments/InfimumBound.lean` has such a bound for
`p = q = 2` and `ν > 0`. -/
theorem IsBlowupForce.mixedNorm_Ioo_pos {ν : ℝ} (hν : 0 ≤ ν) {f : VelocityField}
    (hf : IsBlowupForce ν f) {p q : ℝ≥0∞} (hp : p ≠ 0) (hq : q ≠ 0) :
    0 < mixedNorm p q f (volume.restrict (Ioo 0 1)) volume := by
  obtain ⟨u, P, K, hc⟩ := hf
  exact NavierStokesR3.mixedNorm_Ioo_pos hν (blowupAt_one_iff.2 hc) hp hq

/-! ## The singular time as a parameter -/

/-- A blowup force at viscosity `ν` with singular time `T`: the field `f` is the force of a flow
with the properties `BlowupAt ν T`, which are the properties of Theorem 1.1 with the singular
time `T` in place of one. That is, there are a velocity `u`, a pressure `p` and a set `K` with
`BlowupAt ν T u p f K`. For `T = 1` this is `IsBlowupForce ν f` (`isBlowupForceAt_one_iff`). For
`T ≤ 0` there is no such field (`NavierStokesR3.BlowupAt.pos`). -/
def IsBlowupForceAt (ν T : ℝ) (f : VelocityField) : Prop :=
  ∃ u : VelocityField, ∃ p : PressureField, ∃ K : Set Space, BlowupAt ν T u p f K

/-- The blowup forces with singular time one are the blowup forces of Theorem 1.1:
`IsBlowupForceAt ν 1 f ↔ IsBlowupForce ν f`, for every real `ν` and every field `f`. -/
theorem isBlowupForceAt_one_iff {ν : ℝ} {f : VelocityField} :
    IsBlowupForceAt ν 1 f ↔ IsBlowupForce ν f := by
  simp only [IsBlowupForceAt, IsBlowupForce, blowupAt_one_iff]

/-- **The parabolic dilation keeps the viscosity and moves the singular time.** If `f` is a
blowup force at viscosity `ν` with singular time `T` and `l > 0`, then `dilate (l ^ 3) l f`, the
field `(t, x) ↦ l³ f (l² t, l x)`, is a blowup force at viscosity `ν` with singular time
`T / l²`. Its flow is the dilated flow `l u (l² t, l x)`, `l² p (l² t, l x)`. -/
theorem isBlowupForceAt_dilate {ν T : ℝ} {f : VelocityField} (hf : IsBlowupForceAt ν T f)
    {l : ℝ} (hl : 0 < l) : IsBlowupForceAt ν (T / l ^ 2) (dilate (l ^ 3) l f) := by
  obtain ⟨u, p, K, h⟩ := hf
  exact ⟨_, _, _, blowupAt_dilate h hl⟩

/-- **The dilation is a bijection of the classes.** For every `l > 0`, all real `ν`, `T` and
every field `g`: `g` is a blowup force at viscosity `ν` with singular time `T / l²` if and only
if `g = dilate (l ^ 3) l f` for some blowup force `f` at viscosity `ν` with singular time `T`.
The field `f` is `dilate (l⁻¹ ^ 3) l⁻¹ g`, the dilation of `g` by `1 / l`. -/
theorem isBlowupForceAt_iff_exists_dilate {ν T l : ℝ} (hl : 0 < l) {g : VelocityField} :
    IsBlowupForceAt ν (T / l ^ 2) g ↔
      ∃ f : VelocityField, IsBlowupForceAt ν T f ∧ dilate (l ^ 3) l f = g := by
  have hg : dilate (l ^ 3) l (dilate (l⁻¹ ^ 3) l⁻¹ g) = g := by
    simpa only [inv_inv] using dilate_inv_dilate (inv_ne_zero hl.ne') g
  have hT : T / l ^ 2 / l⁻¹ ^ 2 = T := by
    rw [inv_pow, div_inv_eq_mul, div_mul_cancel₀ T (pow_ne_zero 2 hl.ne')]
  refine ⟨fun h ↦ ⟨dilate (l⁻¹ ^ 3) l⁻¹ g, ?_, hg⟩, ?_⟩
  · have h1 := isBlowupForceAt_dilate h (inv_pos.2 hl)
    rw [hT] at h1
    exact h1
  · rintro ⟨f, hf, rfl⟩
    exact isBlowupForceAt_dilate hf hl

/-- **The mixed norm of the dilated force over a set of times.** For every field `f`, every
`l > 0`, all exponents `p`, `q` in `[0, ∞]` and every measurable set `s` of times, the mixed norm
of `dilate (l ^ 3) l f`, the field `l³ f (l² t, l x)`, over the times `t` with `l² t ∈ s` is
`l ^ scalingExponent p q` times the mixed norm of `f` over the times in `s`. Here
`scalingExponent p q = 3 - 2 / p.toReal - 3 / q.toReal`, where the term of an exponent `∞` or `0`
is absent. The cases `s = univ` and `s = Iio T` are `NavierStokesR3.mixedNorm_dilate_force` and
`NavierStokesR3.mixedNorm_dilate_force_restrict_Iio`. For the exponents `(2, 2)` and `(1, 2)` and
an interval `(0, T)`, the same scaling in the notation with integrals is
`NavierStokesR3.Regularity.integral_l2Sq_dilate` and `cumulativeForceNorm_dilate_sq` of the
folder `NavierStokes/Regularity`, which is not imported here;
`NavierStokes/Experiments/NormBridge.lean` relates the two notations. -/
theorem mixedNorm_dilate_force_restrict {l : ℝ} (hl : 0 < l) (f : VelocityField) (p q : ℝ≥0∞)
    {s : Set ℝ} (hs : MeasurableSet s) :
    mixedNorm p q (dilate (l ^ 3) l f) (volume.restrict ((fun t ↦ l ^ 2 * t) ⁻¹' s)) volume =
      ENNReal.ofReal (l ^ scalingExponent p q) * mixedNorm p q f (volume.restrict s) volume := by
  have h := mixedNorm_parabolic_restrict (l ^ 3) hl 0 f p q hs
  simp only [add_zero] at h
  rw [abs_cube_mul_rpow hl] at h
  exact h

/-- The threshold at viscosity `ν` and singular time `T` for the exponents `p`, `q`: the infimum
of the mixed norm `mixedNorm p q f τ volume` over all blowup forces `f` at viscosity `ν` with
singular time `T`, with values in `[0, ∞]`. The measure `τ` on the time axis defaults to the
Lebesgue measure (the norms over all times); `τ = volume.restrict (Set.Ioo 0 T)` gives the norms
over the times before the singular time. For `T = 1` this is `threshold ν p q τ`
(`thresholdAt_one`). For `T ≤ 0` the class is empty and the value is `∞`. For `ν > 0` and `T > 0`
this file does not prove that the value is positive;
`NavierStokes/Experiments/InfimumBound.lean` proves it for `p = q = 2`. -/
def thresholdAt (ν T : ℝ) (p q : ℝ≥0∞) (τ : Measure ℝ := volume) : ℝ≥0∞ :=
  ⨅ f : VelocityField, ⨅ _ : IsBlowupForceAt ν T f, mixedNorm p q f τ volume

/-- The threshold with singular time one is the threshold of the class of Theorem 1.1:
`thresholdAt ν 1 p q τ = threshold ν p q τ`, for every real `ν`, all exponents and every measure
`τ` on the time axis. -/
theorem thresholdAt_one (ν : ℝ) (p q : ℝ≥0∞) (τ : Measure ℝ) :
    thresholdAt ν 1 p q τ = threshold ν p q τ := by
  simp only [thresholdAt, threshold, isBlowupForceAt_one_iff]

/-- The threshold with singular time `T` is the greatest lower bound of the norms of the class:
`c ≤ thresholdAt ν T p q τ` if and only if `c ≤ mixedNorm p q f τ volume` for every blowup force
`f` at viscosity `ν` with singular time `T`. -/
theorem le_thresholdAt_iff {ν T : ℝ} {p q : ℝ≥0∞} {τ : Measure ℝ} {c : ℝ≥0∞} :
    c ≤ thresholdAt ν T p q τ ↔
      ∀ f : VelocityField, IsBlowupForceAt ν T f → c ≤ mixedNorm p q f τ volume :=
  le_iInf₂_iff

/-- **The law of the threshold under the parabolic dilation, over a set of times.** For every
`l > 0`, all real `ν`, `T`, all exponents `p`, `q` in `[0, ∞]` and every measurable set `s` of
times, the infimum at singular time `T / l²` of the norms over the times `t` with `l² t ∈ s` is
`l ^ scalingExponent p q` times the infimum at singular time `T` of the norms over the times in
`s`, at the same viscosity. The reason: the blowup forces with singular time `T / l²` are exactly
the dilated blowup forces with singular time `T` (`isBlowupForceAt_iff_exists_dilate`), and the
dilation multiplies the norm by this factor (`mixedNorm_dilate_force_restrict`). For `T ≤ 0` both
sides are `∞`. -/
theorem thresholdAt_dilate {l : ℝ} (hl : 0 < l) (ν T : ℝ) (p q : ℝ≥0∞) {s : Set ℝ}
    (hs : MeasurableSet s) :
    thresholdAt ν (T / l ^ 2) p q (volume.restrict ((fun t ↦ l ^ 2 * t) ⁻¹' s)) =
      ENNReal.ofReal (l ^ scalingExponent p q) * thresholdAt ν T p q (volume.restrict s) :=
  iInf_eq_mul_iInf (ENNReal.ofReal_pos.2 (Real.rpow_pos_of_pos hl _)).ne' ENNReal.ofReal_ne_top
    (dilate (l ^ 3) l) (fun _ ↦ isBlowupForceAt_iff_exists_dilate hl)
    fun f _ ↦ mixedNorm_dilate_force_restrict hl f p q hs

/-- For `T > 0`, the times `t` with `t / T` in `(0, 1)` are the times in `(0, T)`. -/
private theorem preimage_inv_mul_Ioo {T : ℝ} (hT : 0 < T) :
    (fun t : ℝ ↦ T⁻¹ * t) ⁻¹' Ioo 0 1 = Ioo 0 T := by
  ext t
  simp only [mem_preimage, mem_Ioo]
  exact and_congr (mul_pos_iff_of_pos_left (inv_pos.2 hT)) (by rw [inv_mul_lt_iff₀ hT, mul_one])

/-- **The law of the singular time, over a set of times that is scaled with `T`.** For every
`T > 0`, every real `ν`, all exponents `p`, `q` in `[0, ∞]` and every measurable set `s` of
times, the infimum at singular time `T` of the norms over the times `t` with `t / T ∈ s` is
`T ^ (-(scalingExponent p q) / 2)` times the infimum at singular time one of the norms over the
times in `s`, at the same viscosity. This is `thresholdAt_dilate` for `l = T ^ (-1/2)`. -/
theorem thresholdAt_restrict_eq_mul_threshold {T : ℝ} (hT : 0 < T) (ν : ℝ) (p q : ℝ≥0∞)
    {s : Set ℝ} (hs : MeasurableSet s) :
    thresholdAt ν T p q (volume.restrict ((fun t ↦ T⁻¹ * t) ⁻¹' s)) =
      ENNReal.ofReal (T ^ (-(scalingExponent p q) / 2)) *
        threshold ν p q (volume.restrict s) := by
  have h2 : (Real.sqrt T)⁻¹ ^ 2 = T⁻¹ := by rw [inv_pow, Real.sq_sqrt hT.le]
  have hc : (Real.sqrt T)⁻¹ ^ scalingExponent p q = T ^ (-(scalingExponent p q) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hT.le, ← Real.rpow_mul hT.le]
    congr 1
    ring
  have h := thresholdAt_dilate (inv_pos.2 (Real.sqrt_pos.2 hT)) ν 1 p q hs
  rw [h2, one_div, inv_inv, hc, thresholdAt_one] at h
  exact h

/-- **The law of the singular time.** For every `T > 0`, every real `ν` and all exponents `p`,
`q` in `[0, ∞]`, for the norms over all times,
`thresholdAt ν T p q = T ^ (-(scalingExponent p q) / 2) * threshold ν p q`,
where `threshold ν p q = thresholdAt ν 1 p q` is the infimum at singular time one. The power of
`T` is `-(3 - 2 / p.toReal - 3 / q.toReal) / 2`, where the term of an exponent `∞` or `0` is
absent: it is `-3/2` for `p = q = ∞` (the supremum norm), `-(3 - 3 / q) / 2` for `p = ∞`,
`-(3 - 2 / p) / 2` for `q = ∞`, and `0` on the critical line. -/
theorem thresholdAt_eq_mul_threshold {T : ℝ} (hT : 0 < T) (ν : ℝ) (p q : ℝ≥0∞) :
    thresholdAt ν T p q =
      ENNReal.ofReal (T ^ (-(scalingExponent p q) / 2)) * threshold ν p q := by
  simpa only [preimage_univ, Measure.restrict_univ] using
    thresholdAt_restrict_eq_mul_threshold hT ν p q MeasurableSet.univ

/-- **The law of the singular time, for the norms before the singular time.** For every `T > 0`,
every real `ν` and all exponents `p`, `q` in `[0, ∞]`, the infimum at singular time `T` of the
norms over the time interval `(0, T)` is `T ^ (-(scalingExponent p q) / 2)` times the infimum at
singular time one of the norms over the time interval `(0, 1)`, at the same viscosity. This is
`thresholdAt_restrict_eq_mul_threshold` for the set `(0, 1)`. -/
theorem thresholdAt_Ioo_eq_mul_threshold {T : ℝ} (hT : 0 < T) (ν : ℝ) (p q : ℝ≥0∞) :
    thresholdAt ν T p q (volume.restrict (Ioo 0 T)) =
      ENNReal.ofReal (T ^ (-(scalingExponent p q) / 2)) *
        threshold ν p q (volume.restrict (Ioo 0 1)) := by
  have h := thresholdAt_restrict_eq_mul_threshold hT ν p q
    (measurableSet_Ioo (a := (0 : ℝ)) (b := 1))
  rw [preimage_inv_mul_Ioo hT] at h
  exact h

/-- **The law of the viscosity and of the singular time, over a set of times that is scaled with
`T`.** For all `ν > 0`, `T > 0`, all exponents `p`, `q` in `[0, ∞]` and every measurable set `s`
of times, the infimum at viscosity `ν` and singular time `T` of the norms over the times `t` with
`t / T ∈ s` is `ν ^ (1 / 2 + 3 / (2 * q.toReal)) * T ^ (-(scalingExponent p q) / 2)` times the
infimum at viscosity one and singular time one of the norms over the times in `s`. This is
`thresholdAt_restrict_eq_mul_threshold` and `threshold_eq`. -/
theorem thresholdAt_restrict_eq {ν T : ℝ} (hν : 0 < ν) (hT : 0 < T) (p q : ℝ≥0∞) {s : Set ℝ}
    (hs : MeasurableSet s) :
    thresholdAt ν T p q (volume.restrict ((fun t ↦ T⁻¹ * t) ⁻¹' s)) =
      ENNReal.ofReal (ν ^ (1 / 2 + 3 / (2 * q.toReal)) * T ^ (-(scalingExponent p q) / 2)) *
        threshold 1 p q (volume.restrict s) := by
  rw [thresholdAt_restrict_eq_mul_threshold hT ν p q hs, threshold_eq hν, ← mul_assoc,
    mul_comm (ν ^ _) (T ^ _), ENNReal.ofReal_mul (Real.rpow_nonneg hT.le _)]

/-- **The law of the viscosity and of the singular time.** For all `ν > 0`, `T > 0` and all
exponents `p`, `q` in `[0, ∞]`, for the norms over all times,
`thresholdAt ν T p q = ν ^ (1/2 + 3 / (2 q)) * T ^ (-(3 - 2 / p - 3 / q) / 2) * threshold 1 p q`:
the infimum of the mixed norm over the forces of all flows of the class at viscosity `ν` with
singular time `T` is this factor times the infimum at viscosity one and singular time one. The
exponents are `1 / 2 + 3 / (2 * q.toReal)` and `-(scalingExponent p q) / 2`, where the term of an
exponent `∞` or `0` is absent: for `p = q = ∞` the factor is `ν ^ (1/2) * T ^ (-3/2)`. The
identity is in `[0, ∞]`. Scaling alone does not give positivity;
`NavierStokes/Experiments/InfimumBound.lean` has it for `p = q = 2`.

Why it matters: the one number `threshold 1 p q` determines the infimum at every viscosity and
every singular time. So a lower bound for the force at `ν = T = 1` is a lower bound at all `ν`
and `T`, with this factor.
Proof idea: `thresholdAt_restrict_eq` for the whole time axis. The parabolic dilation maps
the class with singular time one onto the class with singular time `T` and multiplies the norm
over all times by the power of `T`. The spatial rescaling maps the class at viscosity one onto
the class at viscosity `ν` and multiplies the norm by the power of `ν` (`threshold_eq`). -/
@[answers force unforced : all]
theorem thresholdAt_eq {ν T : ℝ} (hν : 0 < ν) (hT : 0 < T) (p q : ℝ≥0∞) :
    thresholdAt ν T p q =
      ENNReal.ofReal (ν ^ (1 / 2 + 3 / (2 * q.toReal)) * T ^ (-(scalingExponent p q) / 2)) *
        threshold 1 p q := by
  simpa only [preimage_univ, Measure.restrict_univ] using
    thresholdAt_restrict_eq hν hT p q MeasurableSet.univ

/-- **The law of the viscosity and of the singular time, for the norms before the singular
time.** For all `ν > 0`, `T > 0` and all exponents `p`, `q` in `[0, ∞]`, the infimum at viscosity
`ν` and singular time `T` of the norms over the time interval `(0, T)` is
`ν ^ (1 / 2 + 3 / (2 * q.toReal)) * T ^ (-(scalingExponent p q) / 2)` times the infimum at
viscosity one and singular time one of the norms over the time interval `(0, 1)`. This is
`thresholdAt_restrict_eq` for the set `(0, 1)`. -/
theorem thresholdAt_Ioo_eq {ν T : ℝ} (hν : 0 < ν) (hT : 0 < T) (p q : ℝ≥0∞) :
    thresholdAt ν T p q (volume.restrict (Ioo 0 T)) =
      ENNReal.ofReal (ν ^ (1 / 2 + 3 / (2 * q.toReal)) * T ^ (-(scalingExponent p q) / 2)) *
        threshold 1 p q (volume.restrict (Ioo 0 1)) := by
  have h := thresholdAt_restrict_eq hν hT p q (measurableSet_Ioo (a := (0 : ℝ)) (b := 1))
  rw [preimage_inv_mul_Ioo hT] at h
  exact h

/-- **On the critical line the threshold does not depend on the singular time.** If
`scalingExponent p q = 0`, then for every `T > 0` and every real `ν`, for the norms over all
times, `thresholdAt ν T p q = threshold ν p q`. -/
theorem thresholdAt_critical {T : ℝ} (hT : 0 < T) (ν : ℝ) {p q : ℝ≥0∞}
    (h : scalingExponent p q = 0) : thresholdAt ν T p q = threshold ν p q := by
  rw [thresholdAt_eq_mul_threshold hT, h, neg_zero, zero_div, Real.rpow_zero, ENNReal.ofReal_one,
    one_mul]

/-- The factor of the law of the viscosity and of the singular time for `p = q = 2`: the
exponents `1 / 2 + 3 / (2 * q.toReal)` and `-(scalingExponent p q) / 2` are `5/4` and `-1/4`. -/
private theorem factor_two_two (ν T : ℝ) :
    ν ^ (1 / 2 + 3 / (2 * (2 : ℝ≥0∞).toReal)) * T ^ (-(scalingExponent 2 2) / 2) =
      ν ^ (5 / 4 : ℝ) * T ^ (-(1 / 4) : ℝ) := by
  have he : (1 : ℝ) / 2 + 3 / (2 * (2 : ℝ≥0∞).toReal) = 5 / 4 := by norm_num
  have hd : -(scalingExponent 2 2) / 2 = -(1 / 4) := by norm_num [scalingExponent]
  rw [he, hd]

/-- **The pair `L^2_t L^2_x`.** For all `ν > 0` and `T > 0`, for the norms over all times,
`thresholdAt ν T 2 2 = ν ^ (5/4) * T ^ (-1/4) * threshold 1 2 2`: the infimum of the norm of
`L^2_t L^2_x` over the forces of all flows of the class at viscosity `ν` with singular time `T` is
`ν ^ (5/4) * T ^ (-1/4)` times the infimum at viscosity one and singular time one. So the best
lower bound for the norm of such a force, as a function of `ν` and `T`, is
`ν ^ (5/4) * T ^ (-1/4)` times the one number `threshold 1 2 2`, and a bound
`c * ν ^ (5/4) * T ^ (-1/4)` with some `c > 0` holds for all `ν` and `T` if and only if this
number is positive (`exists_le_thresholdAt_two_two_iff`). That it is positive is not proved in
this file; it is `NavierStokes.Experiments.InfimumBound.threshold_pos`.

Why it matters: `L^2_t L^2_x` is the pair for which the library has a lower bound for the force
of every flow with blowup (`NavierStokes/Experiments/InfimumBound.lean`), and this identity
gives the dependence of the best bound on `ν` and `T`.
Proof idea: `thresholdAt_eq` for `p = q = 2`, where the two exponents are `5/4` and `-1/4`. -/
@[answers force unforced : all]
theorem thresholdAt_two_two {ν T : ℝ} (hν : 0 < ν) (hT : 0 < T) :
    thresholdAt ν T 2 2 =
      ENNReal.ofReal (ν ^ (5 / 4 : ℝ) * T ^ (-(1 / 4) : ℝ)) * threshold 1 2 2 := by
  rw [thresholdAt_eq hν hT, factor_two_two]

/-- **The pair `L^2_t L^2_x`, for the norms before the singular time.** For all `ν > 0` and
`T > 0`, the infimum at viscosity `ν` and singular time `T` of the norms of `L^2_t L^2_x` over the
time interval `(0, T)` is `ν ^ (5/4) * T ^ (-1/4)` times the infimum at viscosity one and
singular time one of the norms over the time interval `(0, 1)`. -/
theorem thresholdAt_Ioo_two_two {ν T : ℝ} (hν : 0 < ν) (hT : 0 < T) :
    thresholdAt ν T 2 2 (volume.restrict (Ioo 0 T)) =
      ENNReal.ofReal (ν ^ (5 / 4 : ℝ) * T ^ (-(1 / 4) : ℝ)) *
        threshold 1 2 2 (volume.restrict (Ioo 0 1)) := by
  rw [thresholdAt_Ioo_eq hν hT, factor_two_two]

/-- If `X ν T = ν ^ a * T ^ b * x` for all `ν > 0` and `T > 0`, with `x < ∞`, then a bound
`c * ν ^ a * T ^ b ≤ X ν T` for all `ν > 0` and `T > 0` holds for some `c > 0` if and only if
`x > 0`. -/
private theorem exists_le_iff_pos {X : ℝ → ℝ → ℝ≥0∞} {a b : ℝ} {x : ℝ≥0∞}
    (hX : ∀ ν : ℝ, 0 < ν → ∀ T : ℝ, 0 < T → X ν T = ENNReal.ofReal (ν ^ a * T ^ b) * x)
    (hx : x ≠ ∞) :
    (∃ c : ℝ, 0 < c ∧ ∀ ν : ℝ, 0 < ν → ∀ T : ℝ, 0 < T →
        ENNReal.ofReal (c * ν ^ a * T ^ b) ≤ X ν T) ↔ 0 < x := by
  refine ⟨fun ⟨c, hc, h⟩ ↦ ?_, fun hpos ↦
    ⟨x.toReal, ENNReal.toReal_pos hpos.ne' hx, fun ν hν T hT ↦ ?_⟩⟩
  · have h11 := h 1 one_pos 1 one_pos
    simp only [hX 1 one_pos 1 one_pos, Real.one_rpow, mul_one, ENNReal.ofReal_one,
      one_mul] at h11
    exact (ENNReal.ofReal_pos.2 hc).trans_le h11
  · have hφ : 0 ≤ ν ^ a * T ^ b :=
      mul_nonneg (Real.rpow_nonneg hν.le _) (Real.rpow_nonneg hT.le _)
    rw [hX ν hν T hT, mul_assoc, mul_comm x.toReal, ENNReal.ofReal_mul hφ,
      ENNReal.ofReal_toReal hx]

/-- **A lower bound of the scaling form, for all viscosities and singular times, is the
positivity of one number.** For all exponents `p`, `q` in `[0, ∞]` and every measurable set `s`
of times, the following are equivalent. (1) There is `c > 0` such that for all `ν > 0` and
`T > 0` the infimum `thresholdAt` at viscosity `ν` and singular time `T` of the norms over the
times `t` with `t / T ∈ s` is at least
`c * ν ^ (1 / 2 + 3 / (2 * q.toReal)) * T ^ (-(scalingExponent p q) / 2)`; by
`le_thresholdAt_iff` this says that every blowup force at viscosity `ν` with singular time `T`
has at least this norm. (2) The infimum at viscosity one and singular time one of the norms over
the times in `s` is positive. For `s = univ` the norms are over all times, for `s = (0, 1)` over
the times before the singular time. Neither side is proved in this file. For `p = q = 2` and
`s = univ` or `s = (0, 1)` the second statement is
`NavierStokes.Experiments.InfimumBound.threshold_pos`, `threshold_Ioo_pos`. Above the critical
line it is false (`threshold_supercritical`). -/
theorem exists_le_thresholdAt_iff (p q : ℝ≥0∞) {s : Set ℝ} (hs : MeasurableSet s) :
    (∃ c : ℝ, 0 < c ∧ ∀ ν : ℝ, 0 < ν → ∀ T : ℝ, 0 < T →
        ENNReal.ofReal
            (c * ν ^ (1 / 2 + 3 / (2 * q.toReal)) * T ^ (-(scalingExponent p q) / 2)) ≤
          thresholdAt ν T p q (volume.restrict ((fun t ↦ T⁻¹ * t) ⁻¹' s))) ↔
      0 < threshold 1 p q (volume.restrict s) :=
  exists_le_iff_pos (fun _ hν _ hT ↦ thresholdAt_restrict_eq hν hT p q hs)
    (threshold_lt_top one_pos p q _).ne

/-- **The lower bound `c * ν ^ (5/4) * T ^ (-1/4)` in `L^2_t L^2_x` is the positivity of
`threshold 1 2 2`.** There is `c > 0` with
`c * ν ^ (5/4) * T ^ (-1/4) ≤ thresholdAt ν T 2 2` for all `ν > 0` and `T > 0`, that is, such
that every blowup force at viscosity `ν` with singular time `T` has norm at least
`c * ν ^ (5/4) * T ^ (-1/4)` in `L^2_t L^2_x` over all times, if and only if
`0 < threshold 1 2 2`. Neither side is proved here: this file does not show that
`threshold 1 2 2` is positive; `NavierStokes.Experiments.InfimumBound.threshold_pos` does.

Why it matters: the question whether the force of a blowup is bounded below in `L^2_t L^2_x`,
with the powers of `ν` and `T` of the scaling, is the positivity of one number.
Proof idea: `thresholdAt_two_two` writes the infimum as `ν ^ (5/4) * T ^ (-1/4)` times
`threshold 1 2 2`, which is finite (`threshold_lt_top`). So the best constant is that number. -/
@[answers force unforced : all]
theorem exists_le_thresholdAt_two_two_iff :
    (∃ c : ℝ, 0 < c ∧ ∀ ν : ℝ, 0 < ν → ∀ T : ℝ, 0 < T →
        ENNReal.ofReal (c * ν ^ (5 / 4 : ℝ) * T ^ (-(1 / 4) : ℝ)) ≤ thresholdAt ν T 2 2) ↔
      0 < threshold 1 2 2 :=
  exists_le_iff_pos (fun _ hν _ hT ↦ thresholdAt_two_two hν hT)
    (threshold_lt_top one_pos 2 2 volume).ne

/-- **The same equivalence for the norms before the singular time.** There is `c > 0` such that
for all `ν > 0` and `T > 0` every blowup force at viscosity `ν` with singular time `T` has norm
at least `c * ν ^ (5/4) * T ^ (-1/4)` in `L^2_t L^2_x` over the time interval `(0, T)`, if and
only if the infimum at viscosity one and singular time one of the norms over `(0, 1)` is
positive. Neither side is proved in this file. The right side is
`NavierStokes.Experiments.InfimumBound.threshold_Ioo_pos`, from the lower bound
`NavierStokesR3.Regularity.blowupAt_forceL2Sq_gt` of the folder `NavierStokes/Regularity`. -/
theorem exists_le_thresholdAt_Ioo_two_two_iff :
    (∃ c : ℝ, 0 < c ∧ ∀ ν : ℝ, 0 < ν → ∀ T : ℝ, 0 < T →
        ENNReal.ofReal (c * ν ^ (5 / 4 : ℝ) * T ^ (-(1 / 4) : ℝ)) ≤
          thresholdAt ν T 2 2 (volume.restrict (Ioo 0 T))) ↔
      0 < threshold 1 2 2 (volume.restrict (Ioo 0 1)) :=
  exists_le_iff_pos (fun _ hν _ hT ↦ thresholdAt_Ioo_two_two hν hT)
    (threshold_lt_top one_pos 2 2 _).ne

/-! ## Instances -/

-- The law for the norm over all times, with the default measure.
example {ν : ℝ} (hν : 0 < ν) (p q : ℝ≥0∞) :
    threshold ν p q = ENNReal.ofReal (ν ^ (1 / 2 + 3 / (2 * q.toReal))) * threshold 1 p q :=
  threshold_eq hν p q volume

-- The law for the norm over the times before the singular time.
example {ν : ℝ} (hν : 0 < ν) (p q : ℝ≥0∞) :
    threshold ν p q (volume.restrict (Ioo 0 1)) =
      ENNReal.ofReal (ν ^ (1 / 2 + 3 / (2 * q.toReal))) *
        threshold 1 p q (volume.restrict (Ioo 0 1)) :=
  threshold_eq hν p q _

-- The exponent at `q = ∞`, the supremum norm in space: the factor is `ν ^ (1/2)`, for every `p`.
example {ν : ℝ} (hν : 0 < ν) (p : ℝ≥0∞) (τ : Measure ℝ) :
    threshold ν p ∞ τ = ENNReal.ofReal (ν ^ (1 / 2 : ℝ)) * threshold 1 p ∞ τ := by
  have he : (1 : ℝ) / 2 + 3 / (2 * (∞ : ℝ≥0∞).toReal) = 1 / 2 := by norm_num
  have h := threshold_eq hν p ∞ τ
  rw [he] at h
  exact h

-- The critical pair `L^∞_t L^1_x`: the factor is `ν ^ 2`.
example {ν : ℝ} (hν : 0 < ν) (τ : Measure ℝ) :
    threshold ν ∞ 1 τ = ENNReal.ofReal (ν ^ 2) * threshold 1 ∞ 1 τ := by
  have hs : scalingExponent ∞ 1 = 0 := by norm_num [scalingExponent]
  have he : (2 : ℝ) - 1 / (∞ : ℝ≥0∞).toReal = 2 := by norm_num
  have h := threshold_critical hν hs τ
  rw [he, Real.rpow_two] at h
  exact h

-- The subcritical pair `L^2_t L^2_x`: the factor is `ν ^ (5/4)`.
example {ν : ℝ} (hν : 0 < ν) (τ : Measure ℝ) :
    threshold ν 2 2 τ = ENNReal.ofReal (ν ^ (5 / 4 : ℝ)) * threshold 1 2 2 τ := by
  have he : (1 : ℝ) / 2 + 3 / (2 * (2 : ℝ≥0∞).toReal) = 5 / 4 := by norm_num
  have h := threshold_eq hν 2 2 τ
  rw [he] at h
  exact h

-- The threshold over the times before the singular time is at most the threshold over all times.
example (ν : ℝ) (p q : ℝ≥0∞) : threshold ν p q (volume.restrict (Ioo 0 1)) ≤ threshold ν p q :=
  threshold_mono p q Measure.restrict_le_self

-- The premises of the statements on the value are satisfiable: `L^1_t L^1_x` is supercritical, and
-- the two measures are finite on compact sets and at most the Lebesgue measure.
example {ν : ℝ} (hν : 0 < ν) : threshold ν 1 1 = 0 :=
  threshold_supercritical hν (by rw [scalingExponent_one_one]; norm_num) le_rfl

example {ν : ℝ} (hν : 0 < ν) : threshold ν 1 1 (volume.restrict (Ioo 0 1)) = 0 :=
  threshold_supercritical hν (by rw [scalingExponent_one_one]; norm_num)
    Measure.restrict_le_self

example {ν : ℝ} (hν : 0 < ν) : threshold ν 2 (3 / 2) < ∞ :=
  threshold_lt_top hν 2 (3 / 2) volume

example {ν : ℝ} (hν : 0 < ν) : threshold ν 2 (3 / 2) (volume.restrict (Ioo 0 1)) < ∞ :=
  threshold_lt_top hν 2 (3 / 2) _

-- For `ν > 0` and `T > 0` there is a blowup force at viscosity `ν` with singular time `T`, and
-- the threshold is finite.
example {ν T : ℝ} (hν : 0 < ν) (hT : 0 < T) : ∃ f : VelocityField, IsBlowupForceAt ν T f := by
  obtain ⟨u, P, f, K, h, -⟩ := exists_blowupAt hν hT
  exact ⟨f, u, P, K, h⟩

example {ν T : ℝ} (hν : 0 < ν) (hT : 0 < T) (p q : ℝ≥0∞) : thresholdAt ν T p q < ∞ := by
  rw [thresholdAt_eq_mul_threshold hT]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (threshold_lt_top hν p q volume)

-- Above the critical line the threshold is zero at every singular time.
example {ν T : ℝ} (hν : 0 < ν) (hT : 0 < T) {p q : ℝ≥0∞} (h : scalingExponent p q < 0) :
    thresholdAt ν T p q = 0 := by
  rw [thresholdAt_eq_mul_threshold hT, threshold_supercritical hν h le_rfl, mul_zero]

-- On the critical line the factor is `ν ^ (2 - 1 / p)` at every singular time.
example {ν T : ℝ} (hν : 0 < ν) (hT : 0 < T) {p q : ℝ≥0∞} (h : scalingExponent p q = 0) :
    thresholdAt ν T p q = ENNReal.ofReal (ν ^ (2 - 1 / p.toReal)) * threshold 1 p q := by
  rw [thresholdAt_critical hT ν h, threshold_critical hν h]

-- On the critical line the threshold for the norms before the singular time does not depend on
-- the singular time either.
example {T : ℝ} (hT : 0 < T) (ν : ℝ) {p q : ℝ≥0∞} (h : scalingExponent p q = 0) :
    thresholdAt ν T p q (volume.restrict (Ioo 0 T)) =
      threshold ν p q (volume.restrict (Ioo 0 1)) := by
  rw [thresholdAt_Ioo_eq_mul_threshold hT, h, neg_zero, zero_div, Real.rpow_zero,
    ENNReal.ofReal_one, one_mul]

-- The supremum norm, `p = q = ∞`: the factor is `ν ^ (1/2) * T ^ (-3/2)`.
example {ν T : ℝ} (hν : 0 < ν) (hT : 0 < T) :
    thresholdAt ν T ∞ ∞ =
      ENNReal.ofReal (ν ^ (1 / 2 : ℝ) * T ^ (-(3 / 2) : ℝ)) * threshold 1 ∞ ∞ := by
  have he : (1 : ℝ) / 2 + 3 / (2 * (∞ : ℝ≥0∞).toReal) = 1 / 2 := by norm_num
  have hd : -(scalingExponent ∞ ∞) / 2 = -(3 / 2) := by norm_num [scalingExponent]
  have h := thresholdAt_eq hν hT ∞ ∞
  rw [he, hd] at h
  exact h

end NavierStokes.Experiments.ViscosityLaw
