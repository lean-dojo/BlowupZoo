/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import PowerODE.Blowup
import Constants.Propagate

/-!
# The constants of `u' = u ^ p` in the web of constants

## Motivation

How does the blowup time `T = u₀ ^ (1 - p) / (p - 1)` of `PowerODE.blowup` move when the exponent
`p` or the initial value `u₀` moves, and what does a bound of `T` say about the lifespan? This
module registers the answers, which `PowerODE.Blowup` proves in general, in the web of constants
of `Constants.Web`, so that `propagate_constants` proves the best values of the worked example.

## The idea

For `p > 1` and `u₀ ≥ 1` the blowup time is antitone in both data. The power `u₀ ^ (1 - p)` has
a negative exponent, so it does not grow with `u₀`; it does not grow with `p` because `u₀ ≥ 1`;
and `1 / (p - 1)` decreases in `p`. So lower bounds of `p` and `u₀` give an upper bound of `T`,
and upper bounds give a lower bound. `PowerODE.blowup` turns these into bounds of the lifespan: no
solution lives on `[0, T']` with `T' ≥ T`, and the explicit solution lives on `[0, T']` for
every `T' < T`.

The web holds numbers, so its instance is the worked example of the level, `p = 5 / 4` and
`u₀ = 2` (`PowerODE.blowupTime_five_quarters_two`). The data are the constants `Example.p` and
`Example.u₀`, and every relation is a general theorem of `PowerODE.Blowup` at the example, with
the hypotheses of the general theorem as its side conditions. The relations write the blowup time as
`exp (log u₀ * (1 - p)) / (p - 1)`, because the numerical checks of `CAS.Cert` do not evaluate
real powers.

## Main results

* The constants (example): `powerode.p` and `powerode.plow` (bounds of the exponent `5 / 4`),
  `powerode.u0` and `powerode.u0low` (bounds of the initial value `2`), `powerode.T` and
  `powerode.Tlow` (bounds of the blowup time), `powerode.lifespan` and `powerode.lifespanlow`
  (bounds of the lifespan), and the condition `powerode.superlinear` (`p > 1`).
* The relations (example): `Example.T_le` and `Example.le_T` give the blowup time from the data,
  `Example.lifespan_lt` and `Example.le_lifespan` give the lifespan from the blowup time, and
  `Example.superlinear` closes `p > 1`.
* `propagate_constants` at the end of the module proves, in `PowerODE.Example.certified`,
  `3.36358566 ≤ T ≤ 3.36358567`, the same two bounds of the lifespan, and `p > 1` with margin
  `1 / 4`. The level's enclosure `3.3635 < T < 3.3636` is the starting value.

## Relations

The relations are corollaries of `PowerODE.blowup`, of LeanPDE's
`NonlinearHeat.normBlowsUpAt_odeSolution` and of the general theorems `odeBlowUpTime_le_of_le`
and `odeBlowUpTime_eq_exp` of `PowerODE.Blowup` (for all exponents and data). The starting values
of the blowup time are `PowerODE.blowupTime_five_quarters_two`. No module imports this one; the
record of the web (`scripts/ConstantsWeb.lean`) reads its registrations.

## What stays open

The dependence on `p` is proved for `u₀ ≥ 1` only. The data of the example are exact, so no
better value of them can appear; `#constants_whatif` shows what other data would give. The rate
`u (t) = ((p - 1) (T - t)) ^ (-1 / (p - 1))` is the definition of the solution, and no theorem of
the level states it as a bound, so it is not registered.
-/

@[expose] public noncomputable section

open Set
open PDE.Solution.Singularity.FiniteTime PDE.Solution.Singularity.FiniteTime.NonlinearHeat

namespace PowerODE

/-! ## The worked example in the web of constants -/

namespace Example

/-- The exponent `p = 5 / 4` of the worked example `PowerODE.blowupTime_five_quarters_two`. -/
def p : ℝ := 5 / 4

/-- The initial value `u(0) = 2` of the worked example `PowerODE.blowupTime_five_quarters_two`. -/
def u₀ : ℝ := 2

register_constant powerode.p "the exponent p of the worked example u' = u^p, from above" upper
  := p
register_constant powerode.plow "the exponent p of the worked example u' = u^p, from below" lower
  := p
register_constant powerode.u0 "the initial value u(0) of the worked example, from above" upper
  := u₀
register_constant powerode.u0low "the initial value u(0) of the worked example, from below" lower
  := u₀
register_constant powerode.T "the blowup time u(0)^(1-p)/(p-1) of the worked example, from \
  above" upper := odeBlowUpTime p u₀
register_constant powerode.Tlow "the blowup time u(0)^(1-p)/(p-1) of the worked example, from \
  below" lower := odeBlowUpTime p u₀
register_constant powerode.lifespan "an upper bound v of the lifespan of the worked example: \
  every solution on an interval [0, T'] has T' < v" upper
  mono (by
    intro v w hv hvw T u hT h0 hc hd
    exact (hv hT h0 hc hd).trans_le hvw)
  := fun v ↦ ∀ ⦃T : ℝ⦄ ⦃u : ℝ → ℝ⦄, 0 ≤ T → u 0 = u₀ → ContinuousOn u (Icc 0 T) →
    (∀ t ∈ Ico 0 T, HasDerivWithinAt u (u t ^ p) (Ici t) t) → T < v
register_constant powerode.lifespanlow "a lower bound v of the lifespan of the worked example: \
  for every T' < v a solution lives on [0, T']" lower
  := fun v ↦ ∀ T < v, ∃ u : ℝ → ℝ, u 0 = u₀ ∧ ContinuousOn u (Icc 0 T) ∧
    ∀ t ∈ Ico 0 T, HasDerivWithinAt u (u t ^ p) (Ici t) t
register_condition powerode.superlinear "the exponent p of the worked example is above 1, so \
  that its solution blows up" := NormBlowsUpAt (odeSolution p u₀) (odeBlowUpTime p u₀)

/-- The exponent of the example is at most `5 / 4`. -/
@[bounds powerode.p] theorem p_le : p ≤ 5 / 4 := le_rfl

/-- The exponent of the example is at least `5 / 4`. -/
@[bounds powerode.plow] theorem le_p : 5 / 4 ≤ p := le_rfl

/-- The initial value of the example is at most `2`. -/
@[bounds powerode.u0] theorem u₀_le : u₀ ≤ 2 := le_rfl

/-- The initial value of the example is at least `2`. -/
@[bounds powerode.u0low] theorem le_u₀ : 2 ≤ u₀ := le_rfl

/-- The upper end of the enclosure `PowerODE.blowupTime_five_quarters_two`: the blowup time of
the example is at most `3.3636`. -/
@[bounds powerode.T] theorem T_le_enclosure : odeBlowUpTime p u₀ ≤ 3.3636 :=
  blowupTime_five_quarters_two.2.le

/-- The lower end of the enclosure `PowerODE.blowupTime_five_quarters_two`: the blowup time of
the example is at least `3.3635`. -/
@[bounds powerode.Tlow] theorem enclosure_le_T : 3.3635 ≤ odeBlowUpTime p u₀ :=
  blowupTime_five_quarters_two.1.le

/-- **The blowup time from lower bounds of the data.** If `1 < q ≤ p` and `1 ≤ a ≤ u₀`, the
blowup time of the example is at most `exp (log a * (1 - q)) / (q - 1)`, the blowup time of the
data `(q, a)`. This is `odeBlowUpTime_le_of_le`. -/
@[derives powerode.T] theorem T_le (q a : ℝ) (hq : q ≤ p) (ha : a ≤ u₀) (h1 : 1 < q)
    (h2 : 1 ≤ a) : odeBlowUpTime p u₀ ≤ Real.exp (Real.log a * (1 - q)) / (q - 1) :=
  (odeBlowUpTime_le_of_le h1 hq h2 ha).trans_eq (odeBlowUpTime_eq_exp (zero_lt_one.trans_le h2))

/-- **The blowup time from upper bounds of the data.** If `p ≤ r` and `u₀ ≤ b`, and `1 < q ≤ p`
and `1 ≤ a ≤ u₀` put the data where the blowup time is monotone, the blowup time of the example is
at least `exp (log b * (1 - r)) / (r - 1)`, the blowup time of the data `(r, b)`. This is
`odeBlowUpTime_le_of_le` with the roles of the two pairs exchanged. -/
@[derives powerode.Tlow] theorem le_T (r b q a : ℝ) (hr : p ≤ r) (hb : u₀ ≤ b) (hq : q ≤ p)
    (ha : a ≤ u₀) (h1 : 1 < q) (h2 : 1 ≤ a) :
    Real.exp (Real.log b * (1 - r)) / (r - 1) ≤ odeBlowUpTime p u₀ :=
  (odeBlowUpTime_eq_exp (p := r) (u₀ := b) (by linarith)).symm.trans_le
    (odeBlowUpTime_le_of_le (h1.trans_le hq) hr (h2.trans ha) hb)

/-- **No solution outlives an upper bound of the blowup time.** If the blowup time of the example
is at most `x`, and `1 < q ≤ p` and `0 < a ≤ u₀`, every solution of `u' = u ^ p` from `u(0) = u₀`
on an interval `[0, T']` has `T' < x`. This is the exact lifespan of `PowerODE.blowup`. -/
@[derives powerode.lifespan] theorem lifespan_lt (x q a : ℝ) (hx : odeBlowUpTime p u₀ ≤ x)
    (hq : q ≤ p) (ha : a ≤ u₀) (h1 : 1 < q) (h0 : 0 < a) : powerode.lifespan.holds x := by
  intro T u hT hu hc hd
  exact ((blowup (h1.trans_le hq) (h0.trans_le ha)).2.2.2.2 hT hu hc hd).1.trans_le hx

/-- **A solution lives up to a lower bound of the blowup time.** If the blowup time of the example
is at least `x`, and `1 < q ≤ p` and `0 < a ≤ u₀`, then for every `T' < x` the explicit solution
`odeSolution p u₀` solves `u' = u ^ p` on `[0, T']` from `u(0) = u₀`. This is the existence part
of `PowerODE.blowup`. -/
@[derives powerode.lifespanlow] theorem le_lifespan (x q a : ℝ) (hx : x ≤ odeBlowUpTime p u₀)
    (hq : q ≤ p) (ha : a ≤ u₀) (h1 : 1 < q) (h0 : 0 < a) : powerode.lifespanlow.holds x := by
  have h := blowup (h1.trans_le hq) (h0.trans_le ha)
  intro T hT
  have hlt : ∀ t ∈ Icc 0 T, t < odeBlowUpTime p u₀ := fun t ht ↦ (ht.2.trans_lt hT).trans_le hx
  exact ⟨odeSolution p u₀, h.2.1,
    fun t ht ↦ (h.2.2.1 t (hlt t ht)).continuousAt.continuousWithinAt,
    fun t ht ↦ (h.2.2.1 t (hlt t (Ico_subset_Icc_self ht))).hasDerivWithinAt⟩

/-- **The threshold `p > 1`.** If `1 < q ≤ p`, the solution of the example blows up in norm at
its blowup time. The margin of the condition is `q - 1`. This is LeanPDE's
`NonlinearHeat.normBlowsUpAt_odeSolution`, the fourth fact of `PowerODE.blowup`. -/
@[closes powerode.superlinear] theorem superlinear (q : ℝ) (hq : q ≤ p) (h : 1 < q) :
    NormBlowsUpAt (odeSolution p u₀) (odeBlowUpTime p u₀) :=
  normBlowsUpAt_odeSolution (h.trans_le hq)

propagate_constants

end Example

end PowerODE
