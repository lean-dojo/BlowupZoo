/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import Burgers.Data
public import Burgers.ShockTime
public import Constants.Propagate

/-!
# The numbers of level 1 in the web of constants

## Motivation

Which numbers of the Burgers level depend on which, and what does a better bound of the slope of
a datum give for its shock time?

## The idea

The shock time of Burgers' equation from `u₀` is `-1 / min u₀'` (`Burgers.gradient_blowup`).
`Burgers.ShockTime` turns bounds of the slope into bounds of the shock time: a lower bound
`m < 0` of `u₀'` gives a shock time at least `-1 / m`, and a value at most `k < 0` of `u₀'` gives
one at most `-1 / k`. Each of the two data of `Burgers.Data` gets four constants in the web of
constants (`Constants.Web`): a lower bound of its slope (`slope`), an upper bound of its minimum
slope (`minSlope`), and a lower and an upper bound of its shock time (`lifespan` and `shock`).
The binary64 datum also gets a bound of `|u₀|` (`datumBound`) and a bound of the solution
(`solutionBound`), because the characteristic solution takes only values of the datum. The
condition `breaks` of a datum asks for an upper bound `k < 0` of its minimum slope, under which no
classical solution lives for all time; its margin is `-k`.

The proved values are the theorems of `Burgers.Data`: the theorems themselves where their
statement is a bound, and one-line corollaries where it has another form (an equation, a value at
one point, a conjunction). The relations are the theorems of `Burgers.ShockTime`, read for each
datum. `propagate_constants` at the end of the module proves the values that follow.

## Main results

All results are for the two data of `Burgers.Data` (examples).

* The datum `(1 + x²)⁻¹`: its slope is at least `-3 √3 / 8` and reaches it
  (`neg_three_mul_sqrt_three_div_eight_le`, `exists_slope_inv_one_add_sq_le`), and its shock time
  is `8 √3 / 9` (`le_shockTime_inv_one_add_sq`, `shockTime_inv_one_add_sq_le`). Relations:
  `lifespan_inv_one_add_sq`, `shock_inv_one_add_sq`, and the condition `breaks_inv_one_add_sq`.
* The binary64 datum `sineExpCos`: its slope is at least `-1.000000000001` and at most `-1`
  somewhere (`sineExpCosSlope_ge`, `exists_sineExpCosSlope_le`), its shock time is at least
  `0.999999999999` (`le_shockTime_sineExpCos`), and `|u₀| ≤ 1.8313` (`abs_sineExpCos_le`).
  Relations: `lifespan_sineExpCos`, `shock_sineExpCos`, `solutionBound_sineExpCos`, and the
  condition `breaks_sineExpCos`.
* `propagate_constants Burgers.certified` derives that the shock time of `sineExpCos` is at most
  `1` (`Burgers.certified.burgers.sineExpCos.shock`) and that its solution is bounded by `1.8313`
  (`Burgers.certified.burgers.sineExpCos.solutionBound`), and closes both conditions, with
  margins `3 √3 / 8` and `1` (`Burgers.certified.burgers.invOneAddSq.breaks`,
  `Burgers.certified.burgers.sineExpCos.breaks`). The two values restate clauses of
  `Burgers.shockTime_sineExpCos`, here derived from the slope and the bound of the datum; that
  theorem has the stronger `T < 1`.

## Relations

The values are those of `Burgers.shockTime_inv_one_add_sq`, `Burgers.shockTime_sineExpCos` and
the lemmas before them in `Burgers.Data`. The relations are `Burgers.le_conservationShockTime`,
`Burgers.conservationShockTime_le` and `Burgers.not_exists_global_solution` at `a = id`. The
second clause of `Burgers.gradient_blowup`, the shock time as the blowup time
`odeBlowUpTime 2 (-m)` of level 0, is not a relation here. No module of the library imports this
one; `scripts/PrintAxiomsModels.lean` prints the axioms of its theorems, and the export of the
web (`scripts/ConstantsWeb.lean`) reads its record.

## What stays open

The propagation compares values to one part in `10⁷` and rounds a value that it proves outward
to nine digits. From the slopes alone it would prove `1.53960071 ≤ T ≤ 1.53960072` for
`(1 + x²)⁻¹` and `T ≥ 0.999999999` for `sineExpCos`, so the exact `8 √3 / 9` and the twelve
digits of `Burgers.Data` enter as proved values. The bound `1.8313` of `|u₀|` is the sum of the
`|b_k|`; a sharper bound would pass to the solution through `solutionBound_sineExpCos`, and none
is proved.
-/

@[expose] public noncomputable section

open PDE.Common
open PDE.Hyperbolic.ConservationLaw.Scalar

namespace Burgers

set_option linter.missingDocs true

/-! ### The datum `(1 + x²)⁻¹` -/

register_constant burgers.invOneAddSq.slope "a lower bound of the slope -2x/(1 + x²)² of the \
  datum (1 + x²)⁻¹ on the whole line" lower
  mono (fun _ _ hv hvw x ↦ hvw.trans (hv x))
  := fun v ↦ ∀ x : ℝ, v ≤ -2 * x / (1 + x ^ 2) ^ 2
register_constant burgers.invOneAddSq.minSlope "an upper bound of the minimum slope of the datum \
  (1 + x²)⁻¹: a value that its slope reaches or goes below" upper
  mono (fun _ _ ⟨x, hx⟩ hvw ↦ ⟨x, hx.trans hvw⟩)
  := fun v ↦ ∃ x : ℝ, -2 * x / (1 + x ^ 2) ^ 2 ≤ v
register_constant burgers.invOneAddSq.lifespan "a lower bound of the shock time of the Burgers \
  solution from (1 + x²)⁻¹" lower
  mono (fun _ _ hv hvw ↦ (WithTop.coe_le_coe.mpr hvw).trans hv)
  := fun v ↦ (v : WithTop ℝ) ≤ conservationShockTime id fun x : ℝ ↦ (1 + x ^ 2)⁻¹
register_constant burgers.invOneAddSq.shock "an upper bound of the shock time of the Burgers \
  solution from (1 + x²)⁻¹" upper
  mono (fun _ _ hv hvw ↦ hv.trans (WithTop.coe_le_coe.mpr hvw))
  := fun v ↦ conservationShockTime id (fun x : ℝ ↦ (1 + x ^ 2)⁻¹) ≤ (v : WithTop ℝ)
register_condition burgers.invOneAddSq.breaks "the slope of (1 + x²)⁻¹ is negative somewhere, so \
  no classical solution from it lives for all time; the margin is minus the upper bound of the \
  minimum slope"
  := ¬ ∃ v : ℝ^2 → ℝ, (∀ p : ℝ^2, 0 ≤ p 0 → ContDiffAt ℝ 1 v p) ∧
    (∀ p : ℝ^2, 0 ≤ p 0 → (∂[(0 : Fin 2)] v) p + v p * (∂[(1 : Fin 2)] v) p = 0) ∧
    ∀ x, v !₂[0, x] = (1 + x ^ 2)⁻¹

attribute [bounds burgers.invOneAddSq.slope] neg_three_mul_sqrt_three_div_eight_le

/-- The slope of `(1 + x²)⁻¹` reaches `-3 √3 / 8`, at `x = √3 / 3`. -/
@[bounds burgers.invOneAddSq.minSlope]
theorem exists_slope_inv_one_add_sq_le : ∃ x : ℝ, -2 * x / (1 + x ^ 2) ^ 2 ≤ -3 * √3 / 8 :=
  ⟨√3 / 3, slope_inv_one_add_sq_sqrt_three_div_three.le⟩

/-- The shock time of `(1 + x²)⁻¹` is at least `8 √3 / 9`, by `shockTime_inv_one_add_sq`. -/
@[bounds burgers.invOneAddSq.lifespan]
theorem le_shockTime_inv_one_add_sq :
    ((8 * √3 / 9 : ℝ) : WithTop ℝ) ≤ conservationShockTime id fun x : ℝ ↦ (1 + x ^ 2)⁻¹ :=
  shockTime_inv_one_add_sq.1.ge

/-- The shock time of `(1 + x²)⁻¹` is at most `8 √3 / 9`, by `shockTime_inv_one_add_sq`. -/
@[bounds burgers.invOneAddSq.shock]
theorem shockTime_inv_one_add_sq_le :
    conservationShockTime id (fun x : ℝ ↦ (1 + x ^ 2)⁻¹) ≤ ((8 * √3 / 9 : ℝ) : WithTop ℝ) :=
  shockTime_inv_one_add_sq.1.le

/-- **The lifespan of `(1 + x²)⁻¹` from a lower bound of its slope.** If the slope of
`(1 + x²)⁻¹` is at least `m < 0` everywhere, its shock time is at least `-1 / m`, by
`le_conservationShockTime` for `a = id`. -/
@[derives burgers.invOneAddSq.lifespan]
theorem lifespan_inv_one_add_sq (m : ℝ) (hm : ∀ x : ℝ, m ≤ -2 * x / (1 + x ^ 2) ^ 2)
    (hneg : m < 0) :
    ((-1 / m : ℝ) : WithTop ℝ) ≤ conservationShockTime id fun x : ℝ ↦ (1 + x ^ 2)⁻¹ :=
  le_conservationShockTime (fun x ↦ by
    rw [deriv_id, one_mul, (hasDerivAt_inv_one_add_sq x).deriv]
    exact hm x) hneg

/-- **The shock time of `(1 + x²)⁻¹` from a value of its slope.** If the slope of `(1 + x²)⁻¹`
is at most `k < 0` at some point, its shock time is at most `-1 / k`, by
`conservationShockTime_le` for `a = id`. -/
@[derives burgers.invOneAddSq.shock]
theorem shock_inv_one_add_sq (k : ℝ) (hk : ∃ x : ℝ, -2 * x / (1 + x ^ 2) ^ 2 ≤ k)
    (hneg : k < 0) :
    conservationShockTime id (fun x : ℝ ↦ (1 + x ^ 2)⁻¹) ≤ ((-1 / k : ℝ) : WithTop ℝ) := by
  obtain ⟨x, hx⟩ := hk
  exact conservationShockTime_le (ξ := x)
    (by rw [deriv_id, one_mul, (hasDerivAt_inv_one_add_sq x).deriv]; exact hx) hneg

/-- **`(1 + x²)⁻¹` breaks.** If the slope of `(1 + x²)⁻¹` is at most `k < 0` somewhere, no
function that is `C¹` near every point of `[0, ∞) × ℝ` solves Burgers' equation there and takes
the datum at `t = 0`, by `not_exists_global_solution` for `a = id`. -/
@[closes burgers.invOneAddSq.breaks]
theorem breaks_inv_one_add_sq (k : ℝ) (hk : ∃ x : ℝ, -2 * x / (1 + x ^ 2) ^ 2 ≤ k)
    (hneg : k < 0) :
    ¬ ∃ v : ℝ^2 → ℝ, (∀ p : ℝ^2, 0 ≤ p 0 → ContDiffAt ℝ 1 v p) ∧
      (∀ p : ℝ^2, 0 ≤ p 0 → (∂[(0 : Fin 2)] v) p + v p * (∂[(1 : Fin 2)] v) p = 0) ∧
      ∀ x, v !₂[0, x] = (1 + x ^ 2)⁻¹ := by
  obtain ⟨x, hx⟩ := hk
  exact not_exists_global_solution (u₀ := fun x : ℝ ↦ (1 + x ^ 2)⁻¹) contDiff_id
    (fun y ↦ (hasDerivAt_inv_one_add_sq y).differentiableAt)
    (by rw [deriv_id, one_mul, (hasDerivAt_inv_one_add_sq x).deriv]; linarith)

/-! ### The binary64 datum `sineExpCos` -/

register_constant burgers.sineExpCos.slope "a lower bound of the slope of the binary64 datum \
  sineExpCos on the whole line" lower
  mono (fun _ _ hv hvw x ↦ hvw.trans (hv x))
  := fun v ↦ ∀ x : ℝ, v ≤ sineExpCosSlope x
register_constant burgers.sineExpCos.minSlope "an upper bound of the minimum slope of the \
  binary64 datum sineExpCos: a value that its slope reaches or goes below" upper
  mono (fun _ _ ⟨x, hx⟩ hvw ↦ ⟨x, hx.trans hvw⟩)
  := fun v ↦ ∃ x : ℝ, sineExpCosSlope x ≤ v
register_constant burgers.sineExpCos.lifespan "a lower bound of the shock time of the Burgers \
  solution from sineExpCos" lower
  mono (fun _ _ hv hvw ↦ (WithTop.coe_le_coe.mpr hvw).trans hv)
  := fun v ↦ (v : WithTop ℝ) ≤ conservationShockTime id sineExpCos
register_constant burgers.sineExpCos.shock "an upper bound of the shock time of the Burgers \
  solution from sineExpCos" upper
  mono (fun _ _ hv hvw ↦ hv.trans (WithTop.coe_le_coe.mpr hvw))
  := fun v ↦ conservationShockTime id sineExpCos ≤ (v : WithTop ℝ)
register_constant burgers.sineExpCos.datumBound "a bound of |u₀| for the binary64 datum \
  sineExpCos" upper
  mono (fun _ _ hv hvw x ↦ (hv x).trans hvw)
  := fun v ↦ ∀ x : ℝ, |sineExpCos x| ≤ v
register_constant burgers.sineExpCos.solutionBound "a bound of |u| at every point (t, x) for the \
  characteristic solution from sineExpCos" upper
  mono (fun _ _ hv hvw p ↦ (hv p).trans hvw)
  := fun v ↦ ∀ p : ℝ^2, |conservationClassicalSolution id sineExpCos p| ≤ v
register_condition burgers.sineExpCos.breaks "the slope of sineExpCos is negative somewhere, so \
  no classical solution from it lives for all time; the margin is minus the upper bound of the \
  minimum slope"
  := ¬ ∃ v : ℝ^2 → ℝ, (∀ p : ℝ^2, 0 ≤ p 0 → ContDiffAt ℝ 1 v p) ∧
    (∀ p : ℝ^2, 0 ≤ p 0 → (∂[(0 : Fin 2)] v) p + v p * (∂[(1 : Fin 2)] v) p = 0) ∧
    ∀ x, v !₂[0, x] = sineExpCos x

attribute [bounds burgers.sineExpCos.slope] sineExpCosSlope_ge
attribute [bounds burgers.sineExpCos.datumBound] abs_sineExpCos_le

/-- The slope of `sineExpCos` is below `-1` at `π / 2`, by `sineExpCosSlope_pi_div_two_lt`. -/
@[bounds burgers.sineExpCos.minSlope]
theorem exists_sineExpCosSlope_le : ∃ x : ℝ, sineExpCosSlope x ≤ -1 :=
  ⟨Real.pi / 2, sineExpCosSlope_pi_div_two_lt.le⟩

/-- The shock time of `sineExpCos` is at least `0.999999999999`, by `shockTime_sineExpCos`. -/
@[bounds burgers.sineExpCos.lifespan]
theorem le_shockTime_sineExpCos :
    ((0.999999999999 : ℝ) : WithTop ℝ) ≤ conservationShockTime id sineExpCos := by
  obtain ⟨-, T, hT, -, hshock, -⟩ := shockTime_sineExpCos
  rw [hshock]
  exact WithTop.coe_le_coe.mpr hT.le

/-- **The lifespan of `sineExpCos` from a lower bound of its slope.** If the slope of
`sineExpCos` is at least `m < 0` everywhere, its shock time is at least `-1 / m`, by
`le_conservationShockTime` for `a = id`. -/
@[derives burgers.sineExpCos.lifespan]
theorem lifespan_sineExpCos (m : ℝ) (hm : ∀ x : ℝ, m ≤ sineExpCosSlope x) (hneg : m < 0) :
    ((-1 / m : ℝ) : WithTop ℝ) ≤ conservationShockTime id sineExpCos :=
  le_conservationShockTime (fun x ↦ by
    rw [deriv_id, one_mul, (hasDerivAt_sineExpCos x).deriv]
    exact hm x) hneg

/-- **The shock time of `sineExpCos` from a value of its slope.** If the slope of `sineExpCos`
is at most `k < 0` at some point, its shock time is at most `-1 / k`, by
`conservationShockTime_le` for `a = id`. -/
@[derives burgers.sineExpCos.shock]
theorem shock_sineExpCos (k : ℝ) (hk : ∃ x : ℝ, sineExpCosSlope x ≤ k) (hneg : k < 0) :
    conservationShockTime id sineExpCos ≤ ((-1 / k : ℝ) : WithTop ℝ) := by
  obtain ⟨x, hx⟩ := hk
  exact conservationShockTime_le (ξ := x)
    (by rw [deriv_id, one_mul, (hasDerivAt_sineExpCos x).deriv]; exact hx) hneg

/-- **The bound of the solution from the bound of the datum.** If `|sineExpCos| ≤ M`, the
characteristic solution from `sineExpCos` is bounded by `M` at every point, because its value at
a point is the value of the datum at the foot of the characteristic. -/
@[derives burgers.sineExpCos.solutionBound]
theorem solutionBound_sineExpCos (M : ℝ) (hM : ∀ x : ℝ, |sineExpCos x| ≤ M) :
    ∀ p : ℝ^2, |conservationClassicalSolution id sineExpCos p| ≤ M :=
  fun _ ↦ hM _

/-- **`sineExpCos` breaks.** If the slope of `sineExpCos` is at most `k < 0` somewhere, no
function that is `C¹` near every point of `[0, ∞) × ℝ` solves Burgers' equation there and takes
the datum at `t = 0`, by `not_exists_global_solution` for `a = id`. -/
@[closes burgers.sineExpCos.breaks]
theorem breaks_sineExpCos (k : ℝ) (hk : ∃ x : ℝ, sineExpCosSlope x ≤ k) (hneg : k < 0) :
    ¬ ∃ v : ℝ^2 → ℝ, (∀ p : ℝ^2, 0 ≤ p 0 → ContDiffAt ℝ 1 v p) ∧
      (∀ p : ℝ^2, 0 ≤ p 0 → (∂[(0 : Fin 2)] v) p + v p * (∂[(1 : Fin 2)] v) p = 0) ∧
      ∀ x, v !₂[0, x] = sineExpCos x := by
  obtain ⟨x, hx⟩ := hk
  exact not_exists_global_solution contDiff_id contDiff_sineExpCos.differentiable_one (ξ := x)
    (by rw [deriv_id, one_mul, (hasDerivAt_sineExpCos x).deriv]; linarith)

end Burgers

propagate_constants Burgers.certified
