/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import Heat.Blowup
public import Constants.Propagate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The numbers of level 2 in the web of constants

## Motivation

Which numbers does Kaplan's argument on an interval give, which theorems link them, and what
changes when one of them improves?

## The idea

`Heat.blowup` excludes a global solution once the moment `η₀ = ∫ w g` of the datum against the
first Dirichlet eigenfunction exceeds `κ λ`, with the factor `κ = 1` and the eigenvalue
`λ = (π / L)²`. `Heat.lifespan_le` bounds the lifespan by `λ⁻¹ log (η₀ / (η₀ - λ))`. This module
puts these numbers into the web of constants of `Constants.Web`.

The factor `κ` is one number for every interval and every datum. The datum `A sin (π x / L)` has
the moment `A π / 4`, so a factor `κ ≥ 0` excludes global solutions from it once `A L² > 4 π κ`,
on every interval. On `(0, π)` this is the threshold `4 π κ / π²` of the amplitude of `A sin x`.

For the datum `4 sin x` on `(0, π)` the eigenvalue is `1`, the moment is `π`, and the bound of
the lifespan is the number `log (π / (π - 1))`. The bound `a⁻¹ log (d / (d - a))` grows with the
eigenvalue `a` and decreases with the moment `d` (by the concavity of
the logarithm, `Heat.inv_mul_log_div_sub_le`), so an upper bound `l` of the eigenvalue and a lower
bound `e > l` of the moment bound the lifespan by `l⁻¹ log (e / (e - l))`.

## Main results

* The constants, all upper bounds but the moment: `heat.ratio`, the threshold of `η₀ / λ` (all
  data on every interval); `heat.sine`, the threshold of `A L²` for the sine data on every interval
  (family); `heat.amplitude`, the threshold of `A` for `A sin x` on `(0, π)` (family); and for the
  datum `4 sin x` on `(0, π)` (example) the eigenvalue `heat.eigenvalue`, the moment `heat.moment`
  (a lower bound) and the lifespan `heat.lifespan`. The condition `heat.large`: Kaplan's
  hypothesis `η₀ > λ` for that datum (example).
* The proved values: `ratio_le_one` (`1`, from `Heat.blowup`), `Heat.sine_blowup` itself
  (`4 π`), `eigenvalue_pi_le_one` (`1`), `pi_le_moment` (`π`) and `lifespan_pi_le`
  (`log (π / (π - 1))`, from `Heat.sine_lifespan_le_pi`).
* The derivations, each for every value of its inputs: `sine_le_of_ratio` (`4 π κ` from a ratio
  `κ ≥ 0`, family, by `Heat.sine_blowup_of_ratio`), `amplitude_le_of_sine` (`c / π²` from a
  threshold `c` of the sine data, family) and `lifespan_pi_le_of` (`l⁻¹ log (e / (e - l))` from
  bounds `l < e` of the eigenvalue and the moment, example). The condition theorem
  `eigenvalue_lt_moment`, closed by `l < e`.
* `propagate_constants` at the end of the module proves, in the namespace `Heat.certified`, that
  every amplitude `A > 1.27323955` excludes global solutions from `A sin x` on `(0, π)` (this is
  `4 / π` rounded up to nine digits), and the condition `heat.large`, with margin `π - 1`. Kaplan's
  bound at the eigenvalue `1` and the moment `π` is the proved `log (π / (π - 1))`, so the lifespan
  gets no new value.

## Relations

The theorems come from `Heat.Blowup`: `Heat.blowup`, `Heat.sine_blowup_of_ratio` and its case
`κ = 1`, `Heat.sine_blowup`, `Heat.lifespan_le`, `Heat.sine_lifespan_le_pi`,
`Heat.inv_mul_log_div_sub_le` and the moment `Heat.integral_eigenfunction_mul_sine` of the sine
data. The web is `Constants.Web` with `Constants.Propagate`. Nothing in the library imports this
module.

## What stays open

The value `1` of `heat.ratio` is the factor of Kaplan's argument: the module proves upper bounds
of the thresholds, never their exact values. The eigenvalue and the moment of `4 sin x` are exact,
so their values do not improve; `#constants_whatif` shows how the lifespan moves with them, and
nothing it prints is proved. `Heat.sine_blowup_pi` takes the amplitude `13 / 10`, above the
certified `1.27323955`.
-/

@[expose] public noncomputable section

open MeasureTheory Set Real
open HeatEquation.Nonlinear (IsInteriorDirichletSquareSolution)

namespace Heat

/-! ## The thresholds -/

register_constant heat.ratio "the ratio of the moment to the eigenvalue above which a datum has \
  no global solution: on every interval (0, L), a datum g ≥ 0 whose moment against the first \
  Dirichlet eigenfunction exceeds this number times (π / L)² has no global solution of \
  u_t - u_xx = u² with zero boundary values" upper
  mono (by
    intro v w hv hvw L g hL hg h
    exact hv hL hg ((mul_le_mul_of_nonneg_right hvw (sq_nonneg _)).trans_lt h))
  := fun k ↦ ∀ {L : ℝ} {g : ℝ^1 → ℝ}, 0 < L → (∀ x ∈ interval L, 0 ≤ g x) →
    k * (π / L) ^ 2 < ∫ x in interval L, eigenfunction L x * g x →
    ¬ ∀ T > 0, ∃ u, IsInteriorDirichletSquareSolution (interval L) T g u
register_constant heat.sine "the threshold of A L² for the sine data: on every interval (0, L), \
  the datum A sin (π x / L) has no global solution of u_t - u_xx = u² with zero boundary values \
  once A L² is above this number" upper
  mono (by
    intro v w hv hvw L A hL hA
    exact hv hL ((div_le_div_of_nonneg_right hvw (sq_nonneg L)).trans_lt hA))
  := fun c ↦ ∀ {L A : ℝ}, 0 < L → c / L ^ 2 < A →
    ¬ ∀ T > 0, ∃ u,
      IsInteriorDirichletSquareSolution (interval L) T (fun x ↦ A * sin (π * x 0 / L)) u
register_constant heat.amplitude "the threshold of the amplitude on (0, π): the datum A sin x has \
  no global solution of u_t - u_xx = u² with zero boundary values once A is above this number" upper
  mono (by
    intro v w hv hvw A hA
    exact hv (hvw.trans_lt hA))
  := fun a ↦ ∀ {A : ℝ}, a < A →
    ¬ ∀ T > 0, ∃ u, IsInteriorDirichletSquareSolution (interval π) T (fun x ↦ A * sin (x 0)) u

constant_source heat.ratio "Kaplan's argument: S. Kaplan, Comm. Pure Appl. Math. 16 (1963), \
  305-330; L. C. Evans, Partial Differential Equations, 2nd ed., §9.4.1, Theorem 1"

/-- **The ratio is one.** On every interval `(0, L)`, a datum `g ≥ 0` whose moment against the
first Dirichlet eigenfunction exceeds the eigenvalue `(π / L)²` has no global solution. This is
`Heat.blowup`, read as the value `1` of `heat.ratio`. -/
@[bounds heat.ratio] theorem ratio_le_one : heat.ratio.holds 1 := by
  intro L g hL hg h
  exact blowup hL hg (by simpa only [one_mul] using h)

attribute [bounds heat.sine] sine_blowup

/-- **The threshold of the sine data from the ratio.** If the ratio `κ ≥ 0` of the moment to the
eigenvalue excludes global solutions on every interval, then on every interval `(0, L)` the datum
`A sin (π x / L)` has no global solution once `A L² > 4 π κ`: `Heat.sine_blowup_of_ratio`, whose
case `κ = 1` is `Heat.sine_blowup`. -/
@[derives heat.sine] theorem sine_le_of_ratio (k : ℝ) (hk : heat.ratio.holds k) (h0 : 0 ≤ k) :
    heat.sine.holds (4 * π * k) :=
  fun hL hA ↦ sine_blowup_of_ratio h0 hk hL hA

/-- **The amplitude on `(0, π)` from the threshold of the sine data.** A threshold `c` of `A L²`
for the sine data on every interval gives the threshold `c / π²` of the amplitude of `A sin x` on
`(0, π)`: there `A > c / π²` says `A π² > c`, and `sin (π x / π) = sin x`. With `c = 4 π` this is
`4 / π`, below the amplitude `13 / 10` of `Heat.sine_blowup_pi`. -/
@[derives heat.amplitude] theorem amplitude_le_of_sine (c : ℝ) (hc : heat.sine.holds c) :
    heat.amplitude.holds (c / π ^ 2) := by
  intro A hA
  simpa only [mul_div_cancel_left₀ _ pi_ne_zero] using hc pi_pos hA

/-! ## The lifespan of `4 sin x` on `(0, π)` -/

register_constant heat.eigenvalue "the first Dirichlet eigenvalue (π / L)² of the interval \
  (0, π), the damping in Kaplan's bound" upper := (π / π) ^ 2
register_constant heat.moment "the moment of the datum 4 sin x on (0, π) against the first \
  Dirichlet eigenfunction, normalized to integral one" lower
  := ∫ x in interval π, eigenfunction π x * (4 * sin (x 0))
register_constant heat.lifespan "the lifespan of the datum 4 sin x on (0, π): every solution of \
  u_t - u_xx = u² with zero boundary values from it on [0, T] has T at most this number" upper
  mono (by
    intro v w hv hvw T u hu
    exact (hv hu).trans hvw)
  := fun t ↦ ∀ {T : ℝ} {u : ℝ → ℝ^1 → ℝ},
    IsInteriorDirichletSquareSolution (interval π) T (fun x ↦ 4 * sin (x 0)) u → T ≤ t
register_condition heat.large "Kaplan's hypothesis for the datum 4 sin x on (0, π): its moment \
  exceeds the eigenvalue"
  := (π / π) ^ 2 < ∫ x in interval π, eigenfunction π x * (4 * sin (x 0))

constant_source heat.lifespan "Kaplan's argument: the solution of y' = y² - λ y from η₀ > λ \
  blows up at λ⁻¹ log (η₀ / (η₀ - λ))"

/-- The eigenvalue `(π / L)²` of `(0, π)` is `1`. -/
@[bounds heat.eigenvalue] theorem eigenvalue_pi_le_one : heat.eigenvalue.holds 1 :=
  (show (π / π) ^ 2 = 1 by rw [div_self pi_ne_zero, one_pow]).le

/-- The moment of `4 sin x` on `(0, π)` against the first Dirichlet eigenfunction is `π`:
`Heat.integral_eigenfunction_mul_sine` with `A = 4`. -/
@[bounds heat.moment] theorem pi_le_moment : heat.moment.holds π := by
  have h := integral_eigenfunction_mul_sine pi_pos 4
  simp only [mul_div_cancel_left₀ _ pi_ne_zero] at h
  change π ≤ ∫ x in interval π, eigenfunction π x * (4 * sin (x 0))
  rw [h]
  exact (show π = 4 * π / 4 by ring).le

/-- **The lifespan that the level proves.** Every solution from `4 sin x` on `(0, π)` lives at
most `log (π / (π - 1))`, the first half of `Heat.sine_lifespan_le_pi`; its second half rounds this
number up to `0.3832`. -/
@[bounds heat.lifespan] theorem lifespan_pi_le : heat.lifespan.holds (log (π / (π - 1))) := by
  intro T u hu
  exact (sine_lifespan_le_pi hu).1

/-- **Kaplan's hypothesis for `4 sin x` on `(0, π)`.** An upper bound `l` of the eigenvalue below
a lower bound `e` of the moment gives `(π / π)² < ∫ w (4 sin x)`, the hypothesis of
`Heat.lifespan_le` and `Heat.blowup` for this datum. The margin of the condition is `e - l`. -/
@[closes heat.large] theorem eigenvalue_lt_moment (l e : ℝ) (hl : heat.eigenvalue.holds l)
    (he : heat.moment.holds e) (hle : l < e) :
    (π / π) ^ 2 < ∫ x in interval π, eigenfunction π x * (4 * sin (x 0)) :=
  (show (π / π) ^ 2 ≤ l from hl).trans_lt (hle.trans_le he)

/-- **Kaplan's bound for `4 sin x` on `(0, π)`.** An upper bound `l` of the eigenvalue and a lower
bound `e > l` of the moment bound the lifespan of every solution from `4 sin x` on `(0, π)` by
`l⁻¹ log (e / (e - l))`. `Heat.lifespan_le` gives the bound at the eigenvalue and the moment
themselves, and `inv_mul_log_div_sub_le` passes to `l` and `e`. At `l = 1` and `e = π` this is the
bound `log (π / (π - 1))` of `Heat.sine_lifespan_le_pi`. -/
@[derives heat.lifespan] theorem lifespan_pi_le_of (l e : ℝ) (hl : heat.eigenvalue.holds l)
    (he : heat.moment.holds e) (hle : l < e) :
    heat.lifespan.holds (l⁻¹ * log (e / (e - l))) := by
  intro T u hu
  have hg : ∀ x ∈ interval π, 0 ≤ 4 * sin (x 0) := fun x hx ↦
    mul_nonneg (by norm_num) (sin_nonneg_of_nonneg_of_le_pi hx.1.le hx.2.le)
  exact (lifespan_le pi_pos hg (eigenvalue_lt_moment l e hl he hle) hu).trans
    (inv_mul_log_div_sub_le (by positivity) hl hle he)

/-! ## Propagation -/

set_option linter.hashCommand false in
/--
info: heat.amplitude: Heat.certified.heat.amplitude : ∀ {A : ℝ},
  25464791 / 20000000 < A →
    ¬∀ T > 0, ∃ u,
      IsInteriorDirichletSquareSolution (interval π) T (fun x ↦ A * sin (x.ofLp 0)) u
heat.large: Heat.certified.heat.large : (π / π) ^ 2 <
  ∫ (x : ℝ^1) in interval π, eigenfunction π x * (4 * sin (x.ofLp 0)), margin 2.14159
-/
#guard_msgs (whitespace := lax) in
propagate_constants Heat.certified

end Heat
