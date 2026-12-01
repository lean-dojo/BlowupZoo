/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
import NavierStokes.Regularity.Lifetime
import Questions.NavierStokes

/-!
# How the statements of this folder relate to each other and to an earlier one

## Motivation

The folder states its estimates in two directions and at two levels of generality. Read
forwards, they are a priori bounds for smooth flows from rest. Read backwards, they are lower
bounds for the force of every flow of Theorem 1.1. They are stated at singular time one and at
every singular time. And the energy bound from rest has an older form for the flows of
Theorem 1.1. Which statement is a case of which? This module answers with a theorem, with three
statements that are proved again from more general ones and with a checked example, so that the
relations are checked and not only described. It serves question
`force` (Hou's second question; thought experiment `force-size`), which the other modules of
the folder answer.

## The idea

A smooth flow from rest whose force is below the bound has bounded speed before time one. The
contrapositive is a statement of its own: a smooth flow from rest whose speed is unbounded as
`t ↑ 1` has a force that is not below the bound. This is `RestFlow.norm_le_of_small` read
backwards. A flow of Theorem 1.1 is a smooth flow from rest with unbounded speed, so the
necessary bound `candidate_force_product_ge` is a case of this statement.

The other relations need no argument. The class of Theorem 1.1 is the class `BlowupAt ν 1`, so
the bounds at singular time one are the bounds at every singular time read at `T = 1`. A flow of
Theorem 1.1 is a smooth flow from rest, so the energy bound of the older library is a case of
the energy bound from rest. Three of these relations are stated with the command `recovers`
(`Questions.Answers`): it proves the statement of the special result again from the general one,
adds no declaration, so that no statement is in the library twice, and records the link for the
list of the questions. The fourth, for `candidate_force_product_gt`, is checked by an `example`
only: the general theorem at every singular time is itself proved from that special one, by a
dilation, so the example shows that the two statements agree at `T = 1` and is no second proof.

## Main results

Here `F₁ = ∫₀¹ ‖f(t)‖₂ dt` and `F₂² = ∫₀¹ ‖f(t)‖₂² dt`, with norms in `L²(ℝ³)`.

* **all** `NavierStokesR3.Regularity.RestFlow.force_product_ge_of_speedUnbounded`: for every
  smooth flow from rest on `[0, 1)` (`RestFlow`) at a viscosity `ν > 0` whose speed is unbounded
  as `t ↑ 1`: `864 ν¹⁰ ≤ 823543 (F₁ F₂)⁴`. This is the contrapositive of
  `RestFlow.norm_le_of_small`.
* **all** `recovers candidate_force_product_ge`: the statement of that theorem (every flow of
  Theorem 1.1 at `ν > 0`), from `RestFlow.force_product_ge_of_speedUnbounded`.
* **all** `recovers candidate_forceL2Sq_gt`: the statement of that theorem (every flow of
  Theorem 1.1 at `ν > 0`), from `blowupAt_forceL2Sq_gt` at `T = 1`.
* **all** `recovers NavierStokesR3.CompactEnergy.candidate_energy_dissipation_le`: the statement
  of that theorem (every flow of Theorem 1.1 at `ν > 0`), from `RestFlow.energy_dissipation_le`.
* **all** the example: the statement of `candidate_force_product_gt` (every flow of Theorem 1.1
  at `ν > 0`) is the statement of `blowupAt_force_product_gt` at `T = 1`.

## Relations

* `RestFlow.force_product_ge_of_speedUnbounded` is a corollary of `RestFlow.norm_le_of_small`:
  its contrapositive, with
  `NavierStokes.ProblemStatement.unbounded_speed_excludes_uniform_bound`. It generalizes
  `candidate_force_product_ge` from the flows of Theorem 1.1 to every smooth flow from rest with
  unbounded speed: the support of the pressure, the support of the force in positive time and
  the energy bound are not used.
* `blowupAt_force_product_gt` and `blowupAt_forceL2Sq_gt` of `NavierStokes.Regularity.Lifetime`
  generalize `candidate_force_product_gt` and `candidate_forceL2Sq_gt` of
  `NavierStokes.Regularity.ForceBound` from singular time one to every singular time
  (`NavierStokesR3.blowupAt_one_iff`).
* `RestFlow.energy_dissipation_le` generalizes
  `NavierStokesR3.CompactEnergy.candidate_energy_dissipation_le` from the flows of Theorem 1.1
  at `ν > 0` to every smooth flow from rest at `ν ≥ 0`.
* Inside the folder the other relations are already proofs. The module docstrings of
  `NavierStokes.Regularity.ForceBound` and `NavierStokes.Regularity.Lifetime` list them.

No module of the folder imports this one.

## What stays open

* The three statements that are proved again and the example restate earlier results on purpose
  and add no mathematics. The earlier theorems keep their own proofs in their modules.
* The proof of `candidate_force_product_ge` in `NavierStokes.Regularity.ForceBound` does not use
  `RestFlow.norm_le_of_small`: it uses `RestFlow.dissipation_le_of_small` and
  `candidate_dissipation_unbounded`. This module shows that the statement also follows from
  `RestFlow.norm_le_of_small`.
* `blowupAt_force_product_gt` is proved from `candidate_force_product_gt` by a dilation. So the
  example checks that the two statements agree at `T = 1`; it is not a second proof, and
  `recovers` refuses it for that reason. The new proof of `candidate_forceL2Sq_gt` rests on
  `candidate_force_product_gt` as well, through `blowupAt_forceL2Sq_gt`.
* The bound with the constant of the proof is not stated at a singular time other than one.
* The statements on the Dirichlet energy (`candidate_dissipation_unbounded`,
  `candidate_dissipation_rate`, `candidate_dissipation_tendsto`) are not stated for the smooth
  flows from rest with unbounded speed, only for the flows of Theorem 1.1.
-/

noncomputable section

open Set MeasureTheory

namespace NavierStokesR3.Regularity

open ProblemStatement CompactEnergy

variable {ν : ℝ} {u f : VelocityField} {p : PressureField} {K : Set ℝ^3}

/-! ## The necessary bound, read from the a priori bound -/

/-- **A smooth flow from rest with unbounded speed has a force above the bound.** Let
`(u, p, f, K)` be a smooth flow from rest on `[0, 1)` (`RestFlow`) at a viscosity `ν > 0`, and
let its speed be unbounded as `t ↑ 1` (`SpeedUnboundedAtOne u`). Put `F₁ = ∫₀¹ ‖f(t)‖₂ dt` and
`F₂² = ∫₀¹ ‖f(t)‖₂² dt` (norms in `L²(ℝ³)`). Then `864 ν¹⁰ ≤ 823543 (F₁ F₂)⁴`.

Why it matters: it is the a priori bound `RestFlow.norm_le_of_small` read backwards. It also
shows what the necessary bound `candidate_force_product_ge` uses of Theorem 1.1: a smooth flow
from rest whose force is smooth with compact support, and unbounded speed. The support of the
pressure, the support of the force in positive time and the energy bound are not used.
Proof idea: if the bound failed, `RestFlow.norm_le_of_small` would bound the speed on
`[0, 1) × ℝ³`. -/
@[answers force : all]
theorem RestFlow.force_product_ge_of_speedUnbounded (hν : 0 < ν) (hr : RestFlow ν u p f K)
    (hu : SpeedUnboundedAtOne u) :
    864 * ν ^ 10 ≤ 823543 * (cumulativeForceNorm f 1 ^ 2 * forceL2Sq f) ^ 2 := by
  by_contra hsmall
  exact NavierStokes.ProblemStatement.unbounded_speed_excludes_uniform_bound hu
    (hr.norm_le_of_small hν (not_le.mp hsmall))

/-- The statement of `candidate_force_product_ge` follows from
`RestFlow.force_product_ge_of_speedUnbounded`: a flow of Theorem 1.1 is a smooth flow from rest,
and unbounded speed is a clause of Theorem 1.1. -/
recovers candidate_force_product_ge := fun hν hc ↦
  (RestFlow.of_candidate hc).force_product_ge_of_speedUnbounded hν hc.speed_unbounded

/-! ## Singular time one as a case of every singular time -/

-- The statement of `candidate_force_product_gt`, word for word, is the statement of
-- `blowupAt_force_product_gt` at `T = 1`: the class of Theorem 1.1 is the class `BlowupAt ν 1`.
-- This is an `example` and not a `recovers`: `blowupAt_force_product_gt` is proved from
-- `candidate_force_product_gt`.
example (hν : 0 < ν) (hc : CandidateProperties ν u p f K) :
    ν ^ 5 < 36 * (cumulativeForceNorm f 1 ^ 2 * forceL2Sq f) :=
  blowupAt_force_product_gt hν (blowupAt_one_iff.mpr hc)

/-- The statement of `candidate_forceL2Sq_gt` follows from `blowupAt_forceL2Sq_gt` at `T = 1`. -/
recovers candidate_forceL2Sq_gt := fun hν hc ↦ by
  have h := blowupAt_forceL2Sq_gt hν (blowupAt_one_iff.mpr hc)
  rw [mul_one] at h
  exact h

/-! ## The energy bound of the older library as a case of the energy bound from rest -/

/-- The statement of `CompactEnergy.candidate_energy_dissipation_le` follows from
`RestFlow.energy_dissipation_le`: a flow of Theorem 1.1 is a smooth flow from rest. -/
recovers CompactEnergy.candidate_energy_dissipation_le := fun hν _ _ _ _ hc _ hT ↦
  (RestFlow.of_candidate hc).energy_dissipation_le hν.le hT

end NavierStokesR3.Regularity
