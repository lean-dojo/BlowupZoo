/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
import NavierStokes.Experiments.InfimumBound
import NavierStokes.Experiments.Shift
import NavierStokes.Experiments.Thresholds
import Questions.NavierStokes

/-!
# How the statements of this folder relate to each other

## Motivation

The modules of this folder answer parts of the questions of `Questions.NavierStokes` about the
forced Navier–Stokes blowup of Theorem 1.1, each with theorems of its own. Which of these
theorems is the general form, the converse or the instance of another? Most of these relations
are proofs already: the special theorem is proved from the general one. This module states as
theorems four relations that were only sentences of docstrings, so that the kernel checks them.
They bear on the questions `force` and `unforced` (both from Hou's second question; thought
experiments `no-force` and `force-size`) and `zoom` (Hou's fifth question; thought experiment
`depth`).

## The idea

Each theorem below combines two statements of the folder in one or two lines. None needs a new
estimate.

A flow with blowup is at rest until its force starts, and its force vanishes while velocity and
pressure are at rest. Together: at a positive viscosity, rest of the flow until a time and
vanishing of the force until that time are the same statement.

The scaling laws reduce a lower bound `c ν ^ (5/4) T ^ (-1/4)` for the norm of `L^2_t L^2_x` of
the force of every blowup to the positivity of one number, the infimum at viscosity one and
singular time one. The estimate of the folder `NavierStokes/Regularity` makes that number
positive. Together they give the lower bound at all viscosities and all singular times. Above
the critical line the corresponding number is zero, so there no lower bound of the scaling form
holds.

The band condition (EPS), `ε S² ≤ 1`, is one of the conditions on a pulse band of the
construction, and a threshold of (EPS) at an exponent `h'` is a lower bound for these bands at
every exponent `h ≤ h'`. With the certified threshold at `h' = 1/1000` the bound is a number.

## Main results

* **all** `NavierStokes.Experiments.Relations.rest_iff_force_eq_zero`: for `ν > 0`, every flow
  with `NavierStokesR3.BlowupAt ν T` and every real `T₀`: the velocity and the pressure vanish
  at the times of `[0, T₀)` if and only if the force vanishes at the times of `(0, T₀)`.
* **all** `NavierStokes.Experiments.Relations.exists_le_thresholdAt_two_two`: there is `c > 0`
  such that for all `ν > 0` and `T > 0` the force of every flow with `BlowupAt ν T` has norm at
  least `c ν ^ (5/4) T ^ (-1/4)` in `L^2_t L^2_x` over all times.
* **all** `NavierStokes.Experiments.Relations.exists_le_thresholdAt_Ioo_two_two`: the same for
  the norms over the time interval `(0, T)`.
* **construction** `NavierStokes.Experiments.Relations.not_exists_le_thresholdAt_of_supercritical`:
  for exponents `p`, `q` in `[0, ∞]` with `NavierStokesR3.scalingExponent p q < 0` and every
  measurable set `s` of times there is no `c > 0` such that for all `ν > 0` and `T > 0` the
  infimum, over the forces of all flows with `BlowupAt ν T`, of the norm of `L^p_t L^q_x` over
  the times `t` with `t / T ∈ s` is at least
  `c ν ^ (1/2 + 3 / (2 q)) T ^ (-(3 - 2 / p - 3 / q) / 2)`.
* **family** `NavierStokes.Experiments.Relations.le_of_largeBand_1000`: for every exponent
  `h ≤ 1/1000`, all real `M`, `u` and every band `n` with
  `NavierStokes.BasePhaseGeometry.LargeBand h M u n`: `63,850 ≤ n`.

## Relations

* `rest_iff_force_eq_zero` is `NavierStokes.Experiments.Shift.rest_of_force` together with its
  converse at the times `t ≥ 0`, `NavierStokes.Experiments.Shift.force_eq_zero_of_rest`.
* `exists_le_thresholdAt_two_two` is the left side of the equivalence
  `NavierStokes.Experiments.ViscosityLaw.exists_le_thresholdAt_two_two_iff`, from its right side
  `NavierStokes.Experiments.InfimumBound.threshold_pos`. `exists_le_thresholdAt_Ioo_two_two`
  is the same for `NavierStokes.Experiments.ViscosityLaw.exists_le_thresholdAt_Ioo_two_two_iff`
  and `NavierStokes.Experiments.InfimumBound.threshold_Ioo_pos`. With the constant `c = 1/√6`
  the two bounds are `NavierStokes.Experiments.InfimumBound.le_thresholdAt_two_two` and
  `NavierStokes.Experiments.InfimumBound.le_thresholdAt_Ioo_two_two`.
* `not_exists_le_thresholdAt_of_supercritical` is the equivalence
  `NavierStokes.Experiments.ViscosityLaw.exists_le_thresholdAt_iff` together with
  `NavierStokes.Experiments.ViscosityLaw.threshold_supercritical`.
* `le_of_largeBand_1000` is `NavierStokes.Experiments.Thresholds.le_of_largeBand` for the
  certified threshold `NavierStokes.Experiments.Thresholds.square_1000`.
* Relations of the modules `Shift`, `Superposition`, `ViscosityLaw` and `Thresholds` with the
  other modules of the folder that are proofs already:
  `NavierStokes.Experiments.FlatCut.velocity_eq_of_cut` is a corollary of
  `NavierStokes.Experiments.Shift.velocity_eq_of_scale`;
  `NavierStokes.Experiments.FlatAverage.flat_change_not_decisive` uses
  `NavierStokes.Experiments.Shift.rest_unique`;
  `NavierStokes.Experiments.Dependence.exists_later_estimate` uses
  `NavierStokes.Experiments.Shift.later_of_refined`;
  `NavierStokes.Experiments.Dependence.restFlow_of_flowBeforeOne` places the class
  `NavierStokes.Experiments.Superposition.FlowBeforeOne` in the class of the folder
  `NavierStokes/Regularity`;
  `NavierStokes.Experiments.InfimumBound.thresholdAt_two_two_mem` uses
  `NavierStokes.Experiments.ViscosityLaw.thresholdAt_two_two`, which is the case `p = q = 2`
  of `NavierStokes.Experiments.ViscosityLaw.thresholdAt_eq`;
  `NavierStokes.Experiments.Orders.band_ge` is another lower bound for the bands with
  `LargeBand`, from the field `small` in place of the field `epsilon`.

No module of the folder imports this one.

## What stays open

The theorems add no mathematics. The equivalence of rest and force is for `ν > 0` and for the
times `t ≥ 0`; for `ν ≤ 0` only the direction of
`NavierStokes.Experiments.Shift.force_eq_zero_of_rest` is proved. The best constant `c` of the
lower bound in `L^2_t L^2_x` is not determined: it is at least `1/√6`, it is not shown whether
`1/√6` is optimal, and the constants for the norms over `(0, T)` and over all times are not
shown to be equal. On the critical line, and below it for pairs other than `(2, 2)`, neither a
lower bound of the scaling form nor its failure is proved. The number `63,850` is far below the
bound `5708 · 10⁶⁶` of `NavierStokes.Experiments.Orders.band_ge`, which holds under a condition
on the constant `M` of `LargeBand` and not on `h`. The relations of the other modules of the
folder are named in their module docstrings and are not restated here.
-/

open Set MeasureTheory
open scoped ENNReal

namespace NavierStokes.Experiments.Relations

open NavierStokesR3 NavierStokesR3.ProblemStatement

/-! ## The rest of a flow and the start of its force -/

/-- **For `ν > 0` a flow with blowup is at rest exactly until its force starts.** Let `(u, p)`
be a flow with `BlowupAt ν T` for the force `f`, at a viscosity `ν > 0`, and let `T₀` be real.
Then the velocity and the pressure vanish at the times of `[0, T₀)` if and only if the force
vanishes at the times of `(0, T₀)`.

Why it matters: the time at which the force starts is the time at which the flow starts, so
the onset of the motion can be read off the force alone.
Proof idea: if velocity and pressure vanish on an open set of space-time, the residual
vanishes, and the force is the residual (`Shift.force_eq_zero_of_rest`). Conversely the rest
state is unique among the smooth flows of bounded energy, and the pressure of the flow has
compact support in space (`Shift.rest_of_force`). -/
@[answers force : all]
theorem rest_iff_force_eq_zero {ν T T₀ : ℝ} {u f : VelocityField} {p : PressureField}
    {K : Set Space} (hν : 0 < ν) (h : BlowupAt ν T u p f K) :
    (∀ t ∈ Ico (0 : ℝ) T₀, ∀ x : Space, u (t, x) = 0 ∧ p (t, x) = 0) ↔
      ∀ t ∈ Ioo (0 : ℝ) T₀, ∀ x : Space, f (t, x) = 0 :=
  ⟨fun hrest _ ht x ↦ Shift.force_eq_zero_of_rest h le_rfl hrest ht.2 x,
    Shift.rest_of_force hν h⟩

/-! ## The lower bound of the scaling form for the force -/

/-- **A lower bound of the scaling form in `L^2_t L^2_x`, over all times.** There is `c > 0`
such that for all `ν > 0` and `T > 0` the infimum `ViscosityLaw.thresholdAt ν T 2 2`, over the
forces of all flows with `BlowupAt ν T`, of the norm of `L^2_t L^2_x` over all times is at least
`c * ν ^ (5/4) * T ^ (-1/4)`. So the force of every such flow has at least this norm.

Why it matters: the size of the force in this norm is bounded below at every viscosity and
every singular time, with the powers of `ν` and `T` that the scaling of the equations gives.
Proof idea: by `ViscosityLaw.exists_le_thresholdAt_two_two_iff` the bound is the positivity of
the infimum at viscosity one and singular time one, which is `InfimumBound.threshold_pos`. The
constant is not computed here; `InfimumBound.le_thresholdAt_two_two` has `c = 1/√6`. -/
@[answers force unforced : all]
theorem exists_le_thresholdAt_two_two :
    ∃ c : ℝ, 0 < c ∧ ∀ ν : ℝ, 0 < ν → ∀ T : ℝ, 0 < T →
      ENNReal.ofReal (c * ν ^ (5 / 4 : ℝ) * T ^ (-(1 / 4) : ℝ)) ≤
        ViscosityLaw.thresholdAt ν T 2 2 :=
  ViscosityLaw.exists_le_thresholdAt_two_two_iff.2 InfimumBound.threshold_pos

/-- **A lower bound of the scaling form in `L^2_t L^2_x`, before the singular time.** There is
`c > 0` such that for all `ν > 0` and `T > 0` the infimum, over the forces of all flows with
`BlowupAt ν T`, of the norm of `L^2_t L^2_x` over the time interval `(0, T)` is at least
`c * ν ^ (5/4) * T ^ (-1/4)`. So the force of every such flow has at least this norm before its
singular time.

Why it matters: the bound uses the force only at the times at which the equations see it; the
values of the force after the singular time do not enter.
Proof idea: by `ViscosityLaw.exists_le_thresholdAt_Ioo_two_two_iff` the bound is the positivity
of the infimum at viscosity one and singular time one over `(0, 1)`, which is
`InfimumBound.threshold_Ioo_pos`. `InfimumBound.le_thresholdAt_Ioo_two_two` has `c = 1/√6`. -/
@[answers force unforced : all]
theorem exists_le_thresholdAt_Ioo_two_two :
    ∃ c : ℝ, 0 < c ∧ ∀ ν : ℝ, 0 < ν → ∀ T : ℝ, 0 < T →
      ENNReal.ofReal (c * ν ^ (5 / 4 : ℝ) * T ^ (-(1 / 4) : ℝ)) ≤
        ViscosityLaw.thresholdAt ν T 2 2 (volume.restrict (Ioo 0 T)) :=
  ViscosityLaw.exists_le_thresholdAt_Ioo_two_two_iff.2 InfimumBound.threshold_Ioo_pos

/-- **Above the critical line there is no lower bound of the scaling form.** Let `p`, `q` be
exponents in `[0, ∞]` with `scalingExponent p q < 0`, that is `2 / p + 3 / q > 3` for nonzero
finite exponents, and let `s` be a measurable set of times. Then there is no `c > 0` such that
for all `ν > 0` and `T > 0` the infimum, over the forces of all flows with `BlowupAt ν T`, of
the norm of `L^p_t L^q_x` over the times `t` with `t / T ∈ s` is at least
`c * ν ^ (1 / 2 + 3 / (2 * q.toReal)) * T ^ (-(scalingExponent p q) / 2)`. For `s = univ` the
norms are over all times, for `s = (0, 1)` over the times before the singular time.

Why it matters: the lower bound of `exists_le_thresholdAt_two_two` has no counterpart in the
norms above the critical line; there the force of a blowup can be arbitrarily small.
Proof idea: by `ViscosityLaw.exists_le_thresholdAt_iff` such a bound would make the infimum at
viscosity one and singular time one positive, and that infimum is zero
(`ViscosityLaw.threshold_supercritical`). -/
@[answers force unforced : construction]
theorem not_exists_le_thresholdAt_of_supercritical {p q : ℝ≥0∞} (h : scalingExponent p q < 0)
    {s : Set ℝ} (hs : MeasurableSet s) :
    ¬ ∃ c : ℝ, 0 < c ∧ ∀ ν : ℝ, 0 < ν → ∀ T : ℝ, 0 < T →
        ENNReal.ofReal
            (c * ν ^ (1 / 2 + 3 / (2 * q.toReal)) * T ^ (-(scalingExponent p q) / 2)) ≤
          ViscosityLaw.thresholdAt ν T p q (volume.restrict ((fun t ↦ T⁻¹ * t) ⁻¹' s)) :=
  fun hc ↦ ((ViscosityLaw.exists_le_thresholdAt_iff p q hs).1 hc).ne'
    (ViscosityLaw.threshold_supercritical one_pos h Measure.restrict_le_self)

/-! ## The band lower bound from (EPS) -/

/-- **The bands with `LargeBand` at an exponent `h ≤ 1/1000` are at least `63,850`.** For every
real `h ≤ 1/1000`, all real `M`, `u` and every band `n` with
`BasePhaseGeometry.LargeBand h M u n`: `63,850 ≤ n`.

Why it matters: it is the number that the condition (EPS) alone gives for the depth of the
pulse bands under the bound `h ≤ 1/1000` of the Lean proof. The bound `5708 · 10⁶⁶` of
`Orders.band_ge` is larger; it uses another field of `LargeBand` and a condition on `M`.
Proof idea: `Thresholds.le_of_largeBand` with `h' = 1/1000` and the certified threshold
`Thresholds.square_1000` of (EPS). -/
@[answers zoom : family]
theorem le_of_largeBand_1000 {h M u : ℝ} {n : ℕ} (hn : BasePhaseGeometry.LargeBand h M u n)
    (hh : h ≤ 1 / 1000) : 63850 ≤ n :=
  Thresholds.le_of_largeBand hn hh (by norm_num) Thresholds.square_1000

end NavierStokes.Experiments.Relations
