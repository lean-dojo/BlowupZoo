/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
import NavierStokes.Experiments.NormBridge
import NavierStokes.Regularity.Lifetime
import Questions.NavierStokes

/-!
# The infimum of the norm of `L^2_t L^2_x` of the force over the flows with blowup is positive

## Motivation

How small can the force of a blowup be in the norm of `L^2_t L^2_x`: is the infimum over all
flows with blowup positive, and how does it depend on the viscosity and on the singular time?
This answers a part of question `force` (Hou's second question: where does the blowup need the
force, and can the force be removed?), namely how large the force must be, and a part of
question `unforced` (how far is this forced blowup from a blowup without a force?), for the
size of the force along the rescalings. The thought experiment of the site is `force-size`
(size of the force).

For a viscosity `ν > 0` and a singular time `T > 0`, the flows of the class are the tuples
`(u, p, f, K)` with `NavierStokesR3.BlowupAt ν T u p f K`: the properties of Theorem 1.1 with the
singular time `T` in place of one. `NavierStokes.Experiments.ViscosityLaw` proves that the
infimum over this class of the norm of `L^2_t L^2_x` of the force is `ν ^ (5/4) * T ^ (-1/4)`
times its value at `ν = T = 1`, for the norms over all times and for the norms over `(0, T)`,
and it leaves open whether that value is positive. The folder `NavierStokes/Regularity` proves,
for every flow of the class, that `ν ^ 5 < 36 * T * (∫ t in 0..T, ∫ x, ‖f (t, x)‖ ^ 2) ^ 2`
(`NavierStokesR3.Regularity.blowupAt_forceL2Sq_gt`): a classical a priori estimate, in the
notation with integrals. `NavierStokes.Experiments.NormBridge` identifies the two notations.
This file puts the three together.

## The idea

Three facts are combined, and no new estimate is made. The scaling law: two rescalings of the
equations map the class of flows at viscosity `ν` with singular time `T` onto the class at
viscosity one with singular time one, and they multiply the norm of `L^2_t L^2_x` of the force
by a fixed power of `ν` and of `T`. So the infimum of the norm is `ν ^ (5/4) * T ^ (-1/4)` times
the infimum at `ν = T = 1`. The a priori estimate: every flow of the class satisfies
`ν ^ 5 < 36 * T * (∫∫ ‖f‖ ^ 2) ^ 2`, with the integral over `(0, T) × ℝ³`, so a force for which
this integral is too small cannot make a flow from rest blow up at the time `T`. The
translation: that integral is the square of the mixed norm over `(0, T)`. Hence the
force of every flow of the class has norm above `ν ^ (5/4) * T ^ (-1/4) / √6`, the infimum is at
least this number, and the infimum at `ν = T = 1` is at least `1 / √6`, so it is positive. The
norm over all times is at least the norm over `(0, T)`, so the same lower bounds hold for it.

## Main results

Every statement is for the whole class `BlowupAt ν T`, which contains the flows of Theorem 1.1
(the case `T = 1`).

* **all** `NavierStokes.Experiments.InfimumBound.lt_mixedNorm`: for every flow with
  `BlowupAt ν T`, `ν > 0`, the norm of `L^2_t L^2_x` of its force over `(0, T)` exceeds
  `ν ^ (5/4) * T ^ (-1/4) / √6`.
* **all** `NavierStokes.Experiments.InfimumBound.lt_mixedNorm_mul`: for every such flow the
  product of the norms of `L^1_t L^2_x` and `L^2_t L^2_x` of its force over `(0, T)` exceeds
  `ν ^ (5/2) / 6`.
* **all** `NavierStokes.Experiments.InfimumBound.le_thresholdAt_Ioo_two_two`,
  `NavierStokes.Experiments.InfimumBound.le_thresholdAt_two_two`: for `ν > 0` and every real
  `T`, the infimum over the class of the norm of `L^2_t L^2_x` of the force, over `(0, T)` and
  over all times, is at least `ν ^ (5/4) * T ^ (-1/4) / √6`.
* **family** `NavierStokes.Experiments.InfimumBound.inv_sqrt_six_le_threshold_Ioo`,
  `inv_sqrt_six_le_threshold`, `threshold_Ioo_pos`, `threshold_pos`: for the flows at
  `ν = T = 1`, the flows of Theorem 1.1 at viscosity one, the two infima are at least `1 / √6`,
  so they are positive.
* **all** `NavierStokes.Experiments.InfimumBound.thresholdAt_Ioo_two_two_mem`,
  `thresholdAt_two_two_mem`: so for `ν > 0` and `T > 0` each of the two infima is
  `ν ^ (5/4) * T ^ (-1/4)` times a constant `c` that does not depend on `ν` and `T`, with
  `1 / √6 ≤ c < ∞`.

## Relations

* Uses the estimates `NavierStokesR3.Regularity.blowupAt_forceL2Sq_gt` and
  `NavierStokesR3.Regularity.blowupAt_force_product_gt` of the folder `NavierStokes/Regularity`.
  `lt_mixedNorm` and `lt_mixedNorm_mul` are these two estimates in the notation of the mixed
  norms.
* Uses the translations `NavierStokes.Experiments.NormBridge.lt_mixedNorm_iff_of_blowupAt`,
  `NavierStokes.Experiments.NormBridge.lt_mixedNorm_mul_iff_of_blowupAt` and
  `NavierStokes.Experiments.NormBridge.le_thresholdAt_Ioo_two_two_iff`.
* Uses the scaling laws `NavierStokes.Experiments.ViscosityLaw.thresholdAt_Ioo_two_two` and
  `NavierStokes.Experiments.ViscosityLaw.thresholdAt_two_two`, and that the infimum is finite
  (`NavierStokes.Experiments.ViscosityLaw.threshold_lt_top`). `thresholdAt_Ioo_two_two_mem` and
  `thresholdAt_two_two_mem` are these laws with the bounds `1 / √6 ≤ c < ∞` for their constant.
* `threshold_Ioo_pos` and `threshold_pos` are the right sides of the equivalences
  `NavierStokes.Experiments.ViscosityLaw.exists_le_thresholdAt_Ioo_two_two_iff` and
  `NavierStokes.Experiments.ViscosityLaw.exists_le_thresholdAt_two_two_iff`, which that module
  leaves open. So their left sides hold: a lower bound `c * ν ^ (5/4) * T ^ (-1/4)` with some
  `c > 0`, for all `ν > 0` and `T > 0`. `le_thresholdAt_Ioo_two_two` and `le_thresholdAt_two_two`
  give this bound with `c = 1 / √6`.
* Inside the module: `le_thresholdAt_two_two` follows from `le_thresholdAt_Ioo_two_two`, and
  the values at `ν = T = 1` are its case `ν = T = 1`.
* `NavierStokes.Experiments.Relations` imports this module and uses `threshold_pos` and
  `threshold_Ioo_pos`; the docstrings of `NavierStokes.Experiments.ViscosityLaw` name them.

## What stays open

The estimate is that of the folder `NavierStokes/Regularity`; this file adds no analysis. It is not
shown whether the constant `1 / √6` is optimal, and the value of the constant `c` is not determined:
it is not shown that the two constants (over `(0, T)` and over all times) are equal, or that an
infimum is attained. For the other pairs of exponents on or below the critical line no lower bound
is proved: the product bound `lt_mixedNorm_mul` is not a bound for a critical mixed norm, and the
infimum of the norm of `L^1_t L^2_x` alone is zero. The class consists of flows with compact support
in space whose force is smooth with compact support in positive time.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Theorem 1.1: the class of flows.
-/

noncomputable section

namespace NavierStokes.Experiments.InfimumBound

open Set MeasureTheory
open scoped ENNReal
open NavierStokesR3 NavierStokesR3.ProblemStatement NavierStokes.Experiments.ViscosityLaw

variable {ν T : ℝ} {u f : VelocityField} {p : PressureField} {K : Set Space}

/-! ## Every flow -/

/-- **The norm of `L^2_t L^2_x` of the force of a flow with blowup.** For every flow with
`BlowupAt ν T u p f K` at a viscosity `ν > 0`, the norm of `L^2_t L^2_x` of the force over the
time interval `(0, T)` exceeds `ν ^ (5/4) * T ^ (-1/4) / √6`. This is
`NavierStokesR3.Regularity.blowupAt_forceL2Sq_gt` in the notation of the mixed norms.

Why it matters: the force of a blowup cannot be small in `L^2_t L^2_x`. The bound holds for
every flow of the class, so it gives the lower bound for the infimum.
Proof idea: the estimate of the folder `NavierStokes/Regularity`, translated by
`NavierStokes.Experiments.NormBridge.lt_mixedNorm_iff_of_blowupAt`. -/
theorem lt_mixedNorm (hν : 0 < ν) (h : BlowupAt ν T u p f K) :
    ENNReal.ofReal (ν ^ (5 / 4 : ℝ) * T ^ (-(1 / 4) : ℝ) / Real.sqrt 6) <
      mixedNorm 2 2 f (volume.restrict (Ioo 0 T)) volume :=
  (NormBridge.lt_mixedNorm_iff_of_blowupAt h hν.le).1 (Regularity.blowupAt_forceL2Sq_gt hν h)

/-- **The product of the norms of `L^1_t L^2_x` and `L^2_t L^2_x` of the force of a flow with
blowup.** For every flow with `BlowupAt ν T u p f K` at a viscosity `ν > 0`, the product of the
two norms of the force over the time interval `(0, T)` exceeds `ν ^ (5/2) / 6`. This is
`NavierStokesR3.Regularity.blowupAt_force_product_gt` in the notation of the mixed norms. The
product is not a norm of the force; the infimum of the first factor alone over the class is
zero.

Why it matters: the bound `ν ^ (5/2) / 6` does not depend on the singular time. So no flow with
blowup, at any singular time, has a small product of the two norms, although the first factor
alone can be as small as one likes.
Proof idea: the estimate of the folder `NavierStokes/Regularity`, translated by
`NavierStokes.Experiments.NormBridge.lt_mixedNorm_mul_iff_of_blowupAt`. -/
@[answers force : all]
theorem lt_mixedNorm_mul (hν : 0 < ν) (h : BlowupAt ν T u p f K) :
    ENNReal.ofReal (ν ^ (5 / 2 : ℝ) / 6) <
      mixedNorm 1 2 f (volume.restrict (Ioo 0 T)) volume *
        mixedNorm 2 2 f (volume.restrict (Ioo 0 T)) volume :=
  (NormBridge.lt_mixedNorm_mul_iff_of_blowupAt h hν.le).1
    (Regularity.blowupAt_force_product_gt hν h)

/-! ## The infimum over the class -/

/-- **A lower bound for the infimum, for the norms before the singular time.** For every
viscosity `ν > 0` and every real `T`, the infimum over all flows with `BlowupAt ν T` of the norm
of `L^2_t L^2_x` of the force over the time interval `(0, T)` is at least
`ν ^ (5/4) * T ^ (-1/4) / √6`. For `T ≤ 0` the class is empty and the infimum is `∞`.

Why it matters: `NavierStokes.Experiments.ViscosityLaw` leaves open whether this infimum is
positive. Here it is bounded from below by an explicit positive number.
Proof idea: `NavierStokes.Experiments.NormBridge.le_thresholdAt_Ioo_two_two_iff` reduces the
bound to the estimate `NavierStokesR3.Regularity.blowupAt_forceL2Sq_gt` for every flow. -/
theorem le_thresholdAt_Ioo_two_two (hν : 0 < ν) (T : ℝ) :
    ENNReal.ofReal (ν ^ (5 / 4 : ℝ) * T ^ (-(1 / 4) : ℝ) / Real.sqrt 6) ≤
      thresholdAt ν T 2 2 (volume.restrict (Ioo 0 T)) :=
  (NormBridge.le_thresholdAt_Ioo_two_two_iff hν.le).2 fun _ _ _ _ h ↦
    (Regularity.blowupAt_forceL2Sq_gt hν h).le

/-- **A lower bound for the infimum, for the norms over all times.** For every viscosity
`ν > 0` and every real `T`, the infimum over all flows with `BlowupAt ν T` of the norm of
`L^2_t L^2_x` of the force over all times is at least `ν ^ (5/4) * T ^ (-1/4) / √6`: the norm
over all times is at least the norm over `(0, T)`. For `T ≤ 0` the class is empty and the
infimum is `∞`.

Why it matters: every force that makes a flow from rest blow up at the time `T` has norm at
least `ν ^ (5/4) * T ^ (-1/4) / √6` in `L^2_t L^2_x`. So for fixed `ν` and `T` the forces of the
flows with blowup do not approach the zero force in this norm.
Proof idea: `le_thresholdAt_Ioo_two_two`, and the norm over all times is at least the norm over
`(0, T)`. -/
@[answers force unforced : all]
theorem le_thresholdAt_two_two (hν : 0 < ν) (T : ℝ) :
    ENNReal.ofReal (ν ^ (5 / 4 : ℝ) * T ^ (-(1 / 4) : ℝ) / Real.sqrt 6) ≤ thresholdAt ν T 2 2 :=
  (le_thresholdAt_Ioo_two_two hν T).trans
    (iInf₂_mono fun _ _ ↦ eLpNorm_mono_measure _ Measure.restrict_le_self)

/-- **The value at viscosity one and singular time one, before the singular time.** The infimum
over the flows of Theorem 1.1 at viscosity one of the norm of `L^2_t L^2_x` of the force over the
time interval `(0, 1)` is at least `1 / √6`.

Why it matters: this number is the constant of the scaling law for the norms before the
singular time, and it is now bounded from below.
Proof idea: `le_thresholdAt_Ioo_two_two` at `ν = T = 1`; for the singular time one the class is
the class of Theorem 1.1 (`NavierStokes.Experiments.ViscosityLaw.thresholdAt_one`). -/
theorem inv_sqrt_six_le_threshold_Ioo :
    ENNReal.ofReal (1 / Real.sqrt 6) ≤ threshold 1 2 2 (volume.restrict (Ioo 0 1)) := by
  have h := le_thresholdAt_Ioo_two_two one_pos 1
  rwa [thresholdAt_one, Real.one_rpow, Real.one_rpow, one_mul] at h

/-- **The value at viscosity one and singular time one, over all times.** The infimum over the
flows of Theorem 1.1 at viscosity one of the norm of `L^2_t L^2_x` of the force over all times
is at least `1 / √6`.

Why it matters: this number is the constant of the scaling law for the norms over all times.
Proof idea: `inv_sqrt_six_le_threshold_Ioo`, and the infimum does not decrease when the measure
on the time axis grows (`NavierStokes.Experiments.ViscosityLaw.threshold_mono`). -/
theorem inv_sqrt_six_le_threshold : ENNReal.ofReal (1 / Real.sqrt 6) ≤ threshold 1 2 2 :=
  inv_sqrt_six_le_threshold_Ioo.trans (threshold_mono 2 2 Measure.restrict_le_self)

/-- `1 / √6`, as an extended nonnegative real, is positive. -/
private theorem ofReal_inv_sqrt_six_pos : 0 < ENNReal.ofReal (1 / Real.sqrt 6) :=
  ENNReal.ofReal_pos.2 (one_div_pos.2 (Real.sqrt_pos.2 (by norm_num)))

/-- **The infimum at viscosity one and singular time one is positive, for the norms over
`(0, 1)`.** This is the right side of the equivalence
`ViscosityLaw.exists_le_thresholdAt_Ioo_two_two_iff`.

Why it matters: by that equivalence a lower bound `c * ν ^ (5/4) * T ^ (-1/4)` with some `c > 0`
holds for the norm over `(0, T)` of the force of every flow with blowup, for all `ν > 0` and
`T > 0`.
Proof idea: `inv_sqrt_six_le_threshold_Ioo`, and `1 / √6` is positive. -/
theorem threshold_Ioo_pos : 0 < threshold 1 2 2 (volume.restrict (Ioo 0 1)) :=
  ofReal_inv_sqrt_six_pos.trans_le inv_sqrt_six_le_threshold_Ioo

/-- **The infimum at viscosity one and singular time one is positive, for the norms over all
times.** This is the right side of the equivalence
`ViscosityLaw.exists_le_thresholdAt_two_two_iff`.

Why it matters: by that equivalence a lower bound `c * ν ^ (5/4) * T ^ (-1/4)` with some `c > 0`
holds for the norm over all times of the force of every flow with blowup, for all `ν > 0` and
`T > 0`.
Proof idea: `inv_sqrt_six_le_threshold`, and `1 / √6` is positive. -/
theorem threshold_pos : 0 < threshold 1 2 2 :=
  ofReal_inv_sqrt_six_pos.trans_le inv_sqrt_six_le_threshold

/-- **The law of the infimum with its constant, before the singular time.** There is a constant
`c` in `[0, ∞]` with `1 / √6 ≤ c < ∞` such that for all `ν > 0` and `T > 0` the infimum over all
flows with `BlowupAt ν T` of the norm of `L^2_t L^2_x` of the force over the time interval
`(0, T)` is `ν ^ (5/4) * T ^ (-1/4) * c`. The constant is the infimum at `ν = T = 1`; its value
is not determined.

Why it matters: the smallest force of a blowup, measured in `L^2_t L^2_x` before the singular
time, depends on the viscosity and on the singular time through the factor
`ν ^ (5/4) * T ^ (-1/4)` alone, and it is neither zero nor infinite.
Proof idea: the scaling law `NavierStokes.Experiments.ViscosityLaw.thresholdAt_Ioo_two_two`
gives the factor, `inv_sqrt_six_le_threshold_Ioo` bounds the constant from below, and
`NavierStokes.Experiments.ViscosityLaw.threshold_lt_top` says that it is finite. -/
@[answers force unforced : all]
theorem thresholdAt_Ioo_two_two_mem :
    ∃ c : ℝ≥0∞, ENNReal.ofReal (1 / Real.sqrt 6) ≤ c ∧ c < ∞ ∧ ∀ ν : ℝ, 0 < ν → ∀ T : ℝ, 0 < T →
      thresholdAt ν T 2 2 (volume.restrict (Ioo 0 T)) =
        ENNReal.ofReal (ν ^ (5 / 4 : ℝ) * T ^ (-(1 / 4) : ℝ)) * c :=
  ⟨_, inv_sqrt_six_le_threshold_Ioo, threshold_lt_top one_pos 2 2 _,
    fun _ hν _ hT ↦ thresholdAt_Ioo_two_two hν hT⟩

/-- **The law of the infimum with its constant, over all times.** There is a constant `c` in
`[0, ∞]` with `1 / √6 ≤ c < ∞` such that for all `ν > 0` and `T > 0` the infimum over all flows
with `BlowupAt ν T` of the norm of `L^2_t L^2_x` of the force over all times is
`ν ^ (5/4) * T ^ (-1/4) * c`. The constant is the infimum at `ν = T = 1`; its value is not
determined, and it is not shown to be the constant of `thresholdAt_Ioo_two_two_mem`.

Why it matters: the same law with its constant for the norms over all times, which count the
force after the singular time as well.
Proof idea: the scaling law `NavierStokes.Experiments.ViscosityLaw.thresholdAt_two_two`,
`inv_sqrt_six_le_threshold` and `NavierStokes.Experiments.ViscosityLaw.threshold_lt_top`. -/
theorem thresholdAt_two_two_mem :
    ∃ c : ℝ≥0∞, ENNReal.ofReal (1 / Real.sqrt 6) ≤ c ∧ c < ∞ ∧ ∀ ν : ℝ, 0 < ν → ∀ T : ℝ, 0 < T →
      thresholdAt ν T 2 2 = ENNReal.ofReal (ν ^ (5 / 4 : ℝ) * T ^ (-(1 / 4) : ℝ)) * c :=
  ⟨_, inv_sqrt_six_le_threshold, threshold_lt_top one_pos 2 2 volume,
    fun _ hν _ hT ↦ thresholdAt_two_two hν hT⟩

end NavierStokes.Experiments.InfimumBound
