/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import Constants.Web
public import Stretching.Blowup
import Constants.Propagate

/-!
# The numbers of the vortex stretching model in the web of constants

## Motivation

`Stretching.blowup` solves `ω_t = (Hω) ω` in closed form from `-A x / (x² + c²)` and names four
quantities: the blowup time `T = 2 c / A`, the maximum `w (t) = A / (2 c - A t)` of `|ω (·, t)|`,
the velocity gradient `2 w (t)` at the origin and the bound `A π / 2` of the velocity. Measured
in the right unit, none of them depends on `A` or `c`: the blowup time is `1 / max |ω₀|`, the
maximum of `|ω|` is `1 / (T - t)`, the velocity gradient at the origin is `2 / (T - t)`, and the
velocity stays below `π / 2` times `A`. This module enters these numbers in the web of constants
of `Constants.Web`, with the theorems that prove them, next to the numbers of the other levels.

## The idea

Each constant is a statement about the whole family. Its predicate quantifies over all `A, c > 0`
and, for the rates, over the times of `[0, T)`, so a value is a bound for every datum of the
family. The maximum `A / (2 c - A t)` of `|ω (·, t)|` is `1 / (T - t)`, which gives an upper
bound, the constant `stretching.typeI` of a bound of Type I, and a lower bound, the rate
`stretching.rate`, both with the value `1`. Two theorems derive the other values from these. At
`t = 0` the upper bound gives `T |ω (x, 0)| ≤ 1` at every `x`, the blowup time in units of
`1 / max |ω₀|` (`time_le`). The velocity gradient at the origin is twice the maximum of `|ω|`, so
twice the lower bound bounds it from below (`gradient_ge`). `propagate_constants` proves the two
values that follow, `1` and `2`. The bound `π / 2` of the velocity is the one of
`Stretching.blowup`.

## Main results

* `typeI_le`, `rate_ge`: on `[0, T)` the maximum of `|ω (·, t)|` is at most and at least
  `1 / (T - t)`.
* `velocity_le`: `|u (x, t)| ≤ A π / 2`.
* `time_le`: a value `C` of `stretching.typeI` is a value of `stretching.time`. The fields solve
  the model on `[0, T)`, their vorticity is unbounded there, and `T |ω (x, 0)| ≤ C`.
* `gradient_ge`: a value `C` of `stretching.rate` gives the value `2 C` of `stretching.gradient`.
* `Stretching.certified.stretching.time` and `Stretching.certified.stretching.gradient`: the
  values `1` and `2`, proved by `propagate_constants` from `time_le` and `gradient_ge`.

## Relations

The quantities are those of `Stretching.blowup` and `Stretching.isClassicalSolutionOn`; the
maximum of `|ω (·, t)|` is the solution `NonlinearHeat.odeSolution 2 (A / (2 c))` of `w' = w²`,
level 0 of the ladder. The commands and the attributes are those of `Constants.Web` and
`Constants.Propagate`. No other module uses these constants.

## What stays open

The four numbers are exact for this family, and the web records one-sided bounds: both sides are
registered for the maximum of `|ω|` only. Lean does not prove that `π / 2` and the value `1` of
`stretching.time` are the least values. The constants are about the data `-A x / (x² + c²)`; the
solution formula of Constantin, Lax and Majda for general data is not formalized, so the module
gives no number for other data. The level has no condition that must close: its only hypotheses
are `A > 0`, `c > 0` and `t < T`.
-/

@[expose] public section

open Filter Set Topology
open PDE.Solution.Singularity.FiniteTime

namespace Stretching

register_constant stretching.typeI "the constant C of the Type I bound |ω(x, t)| ≤ C / (T - t) of \
    the vorticity on [0, T), with T = 2c/A, for all A, c > 0" upper unit "1/(T - t)"
  mono (fun _ _ hv hvw A c hA hc t ht x ↦
    (hv A c hA hc t ht x).trans (div_le_div_of_nonneg_right hvw (sub_pos.2 ht.2).le))
  := fun C ↦ ∀ A c : ℝ, 0 < A → 0 < c → ∀ t ∈ Ico 0 (2 * c / A), ∀ x,
    |(fields A c).vorticity x t| ≤ C / (2 * c / A - t)

register_constant stretching.rate "the constant C of the blowup rate max |ω(·, t)| ≥ C / (T - t) \
    of the vorticity on [0, T), with T = 2c/A, for all A, c > 0" lower unit "1/(T - t)"
  mono (fun _ _ hv hwv A c hA hc t ht ↦ (hv A c hA hc t ht).imp fun _ hx ↦
    (div_le_div_of_nonneg_right hwv (sub_pos.2 ht.2).le).trans hx)
  := fun C ↦ ∀ A c : ℝ, 0 < A → 0 < c → ∀ t ∈ Ico 0 (2 * c / A), ∃ x,
    C / (2 * c / A - t) ≤ |(fields A c).vorticity x t|

register_constant stretching.gradient "the constant C of the growth u_x(0, t) ≥ C / (T - t) of \
    the velocity gradient at the origin on [0, T), with T = 2c/A, for all A, c > 0" lower
  unit "1/(T - t)"
  mono (fun _ _ hv hwv A c hA hc t ht ↦
    (div_le_div_of_nonneg_right hwv (sub_pos.2 ht.2).le).trans (hv A c hA hc t ht))
  := fun C ↦ ∀ A c : ℝ, 0 < A → 0 < c → ∀ t ∈ Ico 0 (2 * c / A),
    C / (2 * c / A - t) ≤ deriv (fun x ↦ (fields A c).velocity x t) 0

register_constant stretching.velocity "the constant C of the bound |u(x, t)| ≤ C A of the \
    velocity at all x and t, for all A, c > 0" upper unit "A"
  mono (fun _ _ hv hvw A c hA hc x t ↦
    (hv A c hA hc x t).trans (mul_le_mul_of_nonneg_left hvw hA.le))
  := fun C ↦ ∀ A c : ℝ, 0 < A → 0 < c → ∀ x t, |(fields A c).velocity x t| ≤ A * C

register_constant stretching.time "the blowup time of the explicit solution in units of \
    1 / max |ω₀|: a value C means a time T with T |ω(x, 0)| ≤ C at every x such that the fields \
    solve the model on [0, T) and their vorticity is unbounded there, for all A, c > 0" upper
  unit "1/max|ω₀|"
  mono (fun _ _ hv hvw A c hA hc ↦ (hv A c hA hc).imp fun _ h ↦
    ⟨h.1, h.2.1, fun x ↦ (h.2.2 x).trans hvw⟩)
  := fun C ↦ ∀ A c : ℝ, 0 < A → 0 < c → ∃ T : ℝ,
    DeGregorio.IsClassicalSolutionOn 0 (fields A c) (Ico 0 T) ∧
      (∀ B : ℝ, ∃ t ∈ Ico 0 T, ∃ x, B < |(fields A c).vorticity x t|) ∧
      ∀ x, T * |(fields A c).vorticity x 0| ≤ C

constant_source stretching.typeI "BlowupZoo, The blowup ladder, levels 0 to 8, level 3: the \
  maximum of |ω(·, t)| is w(t) = A/(2c - At)" printed := 1
constant_source stretching.rate "BlowupZoo, The blowup ladder, levels 0 to 8, level 3: the maximum \
  of |ω(·, t)| is w(t) = A/(2c - At)" printed := 1
constant_source stretching.gradient "BlowupZoo, The blowup ladder, levels 0 to 8, level 3: the \
  velocity gradient at the origin is 2w(t)" printed := 2
constant_source stretching.velocity "BlowupZoo, The blowup ladder, levels 0 to 8, level 3: the \
  velocity is bounded by Aπ/2" printed := Real.pi / 2
constant_source stretching.time "BlowupZoo, The blowup ladder, levels 0 to 8, level 3: the blowup \
  time is T = 2c/A and the maximum of |ω(·, 0)| is w(0) = A/(2c)" printed := 1

/-- On `[0, T)`, `T = 2 c / A`, the maximum of `|ω (·, t)|` is `1 / (T - t)`: the solution
`A / (2 c - A t)` of `w' = w²` of `Stretching.blowup`, written with the blowup time. -/
private theorem isGreatest_abs_vorticity_inv {A c t : ℝ} (hA : 0 < A) (hc : 0 < c)
    (ht : t ∈ Ico 0 (2 * c / A)) :
    IsGreatest (range fun x ↦ |(fields A c).vorticity x t|) (1 / (2 * c / A - t)) := by
  have h := ((blowup hA hc).2.2.2.2.1 t ht).1
  rwa [NonlinearHeat.odeSolution_two, inv_div, ← one_div] at h

/-- The bound of Type I with `C = 1`: `|ω (x, t)| ≤ 1 / (T - t)` on `[0, T)`, `T = 2 c / A`,
for all `A, c > 0`. -/
@[bounds stretching.typeI] theorem typeI_le : stretching.typeI.holds 1 := by
  intro A c hA hc t ht x
  exact (isGreatest_abs_vorticity_inv hA hc ht).2 ⟨x, rfl⟩

/-- The blowup rate with `C = 1`: on `[0, T)`, `T = 2 c / A`, some `x` has
`|ω (x, t)| ≥ 1 / (T - t)`, for all `A, c > 0`. -/
@[bounds stretching.rate] theorem rate_ge : stretching.rate.holds 1 := by
  intro A c hA hc t ht
  obtain ⟨x, hx⟩ := (isGreatest_abs_vorticity_inv hA hc ht).1
  exact ⟨x, hx.ge⟩

/-- The bound of the velocity with `C = π / 2`: `|u (x, t)| ≤ A π / 2` at all `x` and `t`, for all
`A, c > 0` (`Stretching.blowup`). -/
@[bounds stretching.velocity] theorem velocity_le : stretching.velocity.holds (Real.pi / 2) :=
  fun _ _ hA hc ↦ (blowup hA hc).2.2.2.1

/-- **The blowup time from the bound of Type I.** If `|ω (x, t)| ≤ C / (T - t)` on `[0, T)`,
`T = 2 c / A`, for all `A, c > 0`, then for all `A, c > 0` the fields solve the model on
`[0, T)`, their vorticity is unbounded there, and `T |ω (x, 0)| ≤ C` at every `x`: the solution
blows up no later than `C / max |ω₀|`. -/
@[derives stretching.time] theorem time_le (C : ℝ) (hC : stretching.typeI.holds C) :
    stretching.time.holds C := by
  intro A c hA hc
  have hT : 0 < 2 * c / A := by positivity
  obtain ⟨hsol, -, -, -, hmax, -, hw⟩ := blowup hA hc
  refine ⟨2 * c / A, hsol, fun B ↦ ?_, fun x ↦ ?_⟩
  · obtain ⟨t, hBt, ht⟩ := ((hw.eventually_gt_atTop B).and (Ioo_mem_nhdsLT hT)).exists
    obtain ⟨x, hx⟩ := (hmax t ⟨ht.1.le, ht.2⟩).1.1
    exact ⟨t, ⟨ht.1.le, ht.2⟩, x, hBt.trans_eq hx.symm⟩
  · have h := hC A c hA hc 0 ⟨le_rfl, hT⟩ x
    rw [sub_zero] at h
    exact (le_div_iff₀' hT).1 h

/-- **The velocity gradient at the origin from the blowup rate.** If on `[0, T)`, `T = 2 c / A`,
some `x` has `|ω (x, t)| ≥ C / (T - t)`, for all `A, c > 0`, then `u_x (0, t) ≥ 2 C / (T - t)`
there, because the velocity gradient at the origin is twice the maximum of `|ω (·, t)|`
(`Stretching.blowup`). -/
@[derives stretching.gradient] theorem gradient_ge (C : ℝ) (hC : stretching.rate.holds C) :
    stretching.gradient.holds (2 * C) := by
  intro A c hA hc t ht
  obtain ⟨-, -, -, -, hmax, -, -⟩ := blowup hA hc
  obtain ⟨hgreat, hderiv⟩ := hmax t ht
  obtain ⟨x, hx⟩ := hC A c hA hc t ht
  have hle := hx.trans (hgreat.2 ⟨x, rfl⟩)
  rw [hderiv, mul_div_assoc]
  linarith

propagate_constants

end Stretching
