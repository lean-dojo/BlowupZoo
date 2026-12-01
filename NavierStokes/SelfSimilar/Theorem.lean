/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
import NavierStokes.SelfSimilar.OriginGradient
import NavierStokes.SelfSimilar.ZoomLimit
import Questions.NavierStokes

/-!
# Theorem 1.1 for schedules whose flows have no power-law and no discrete self-similar form

## Motivation

Does a flow with the properties of Theorem 1.1 that the library names have a self-similar
form? This is a part of question `zoom` (Hou's fifth question; thought experiment `zoom` of
the site): is the blowup self-similar near the singular point, and in which sense? The other
files of this folder prove their statements for the named velocity of a schedule of cutoff
scales. This file ties them to Theorem 1.1: for the schedules of
`NavierStokesR3.breakdown_quantitative` the named fields are a flow with the properties of
Theorem 1.1, and that flow has no power-law self-similar form and no discrete self-similarity
on any cylinder around its singular point.

## The idea

The quantitative form of Theorem 1.1 gives schedules `a` with `3 a_j ≤ a_(j+1)` whose fields
have the properties of Theorem 1.1, with some force, at every `ν > 0`. Such a schedule has
`a₀ > 0` and is therefore strictly increasing. So every statement of this folder for strictly
increasing schedules with `a₀ > 0` applies to it. The quantitative form is
`NavierStokesR3.breakdown_quantitative`, and `a₀ > 0` is a property of
`NavierStokesR3.QuantitativeProperties`.

## Main results

* **construction** `NavierStokes.SelfSimilar.breakdown_not_selfSimilar`: there is `C ≥ 1` such
  that for every lower bound and every gap function there is a schedule `a` (existential) with
  the gaps of `breakdown_quantitative`, strictly increasing with `a₀ > 0`, such that at
  every viscosity `ν > 0` the named fields `scheduleVelocity ν a`, `schedulePressure ν a` have
  the conclusions of `breakdown_quantitative`, the velocity has `CoreIsBase ν`, it has no
  self-similar form with a power law on any cylinder around the singular point, and it is not
  discretely self-similar on any such cylinder. This is one schedule for every lower bound
  and gap function: the flows of `breakdown_quantitative`, not every flow with the
  properties of Theorem 1.1.

## Relations

* Uses `NavierStokesR3.breakdown_quantitative` and
  `NavierStokesR3.QuantitativeProperties.large`, and `coreIsBase_scheduleVelocity`,
  `scheduleVelocity_not_selfSimilarOn`, `scheduleVelocity_not_discreteOn` of
  `NavierStokes/SelfSimilar/OriginGradient.lean`.
* Supporting lemma: `strictMono_of_three_mul_le` (a sequence of natural numbers with `a₀ > 0`
  and `3 a_j ≤ a_(j+1)` is strictly increasing), the step from the gaps of the schedule to
  the hypothesis `StrictMono a` of the other statements.
* From its conclusions `StrictMono a`, `0 < a 0` and `CoreIsBase ν`, the other statements of
  the folder follow for the same flows by one application each: the gradient at the singular
  point (`gradient_of_coreIsBase`), no modulated form whose invertible rescalings keep the line
  of `e_x` (`not_modulatedOn_of_coreIsBase`), the two exactly self-similar pieces
  (`scheduleVelocity_exterior_selfSimilarOn`, `scheduleVelocity_axis_selfSimilarOn`) and the
  zoom limit off the active annulus (`exists_norm_zoom_scheduleVelocity_sub_le`).
* `NavierStokesR3.breakdown_coreIsBase` gives, for every `ν > 0`, a flow with the properties of
  Theorem 1.1 and `CoreIsBase ν` without naming its fields; the `_of_coreIsBase` statements
  apply to it as well.

## What stays open

The statement is about the named fields of the schedules that it selects. It says nothing
about another flow with the properties of Theorem 1.1, and nothing about every blowup of the
forced equations. It excludes the power-law form and discrete self-similarity; see
`NavierStokes/SelfSimilar/OriginGradient.lean` for what is not excluded. The zoom limit is
proved off the active annulus only (`NavierStokes/SelfSimilar/ZoomLimit.lean`).
-/

noncomputable section

namespace NavierStokes.SelfSimilar

open ProblemStatement
open NavierStokesR3 (scheduleVelocity schedulePressure QuantitativeProperties CoreIsBase)

/-- A sequence of natural numbers with `a₀ > 0` and `3 a_j ≤ a_(j+1)` for every `j` is strictly
increasing: every term is positive, so `a_j < 3 a_j ≤ a_(j+1)`. -/
theorem strictMono_of_three_mul_le {a : ℕ → ℕ} (h0 : 0 < a 0)
    (h : ∀ j, 3 * a j ≤ a (j + 1)) : StrictMono a := by
  have hpos : ∀ j, 0 < a j := fun j ↦ by
    induction j with
    | zero => exact h0
    | succ j ih => exact lt_of_lt_of_le (by omega) (h j)
  exact strictMono_nat_of_lt_succ fun j ↦ by
    have h1 := h j
    have h2 := hpos j
    omega

/-- **Theorem 1.1 with a flow that has no power-law and no discrete self-similar form.** There
is a constant `C ≥ 1` such that for every natural number `lower` and every gap function `G`
there is a schedule `a` of cutoff scales with `lower ≤ a₀`, `G j (a_j) ≤ a_(j+1)` and
`3 a_j ≤ a_(j+1)`, strictly increasing with `a₀ > 0`, such that for every viscosity `ν > 0`,
with `u = scheduleVelocity ν a` and `p = schedulePressure ν a`:

* some force gives `(u, p)` the properties of Theorem 1.1 at viscosity `ν`, and every force
  that does has no global smooth solution of bounded energy from rest and has
  `QuantitativeProperties ν a₀ C u p f` (the statement of `breakdown_quantitative`);
* `u` has `CoreIsBase ν`: near the origin it is the rescaled base flow;
* for all real `α`, `β`, every profile `U` and all `T < 1`, `ρ > 0`, the identity
  `u (t, x) = (1 - t)^(-α) • U ((1 - t)^(-β) • x)` fails at some point of the cylinder
  `T < t < 1`, `‖x‖ < ρ`;
* for every factor `lam > 0`, `lam ≠ 1`, all real `α`, `β` and all `T < 1`, `ρ > 0`, the
  identity `u (t, x) = lam^α • u (1 - lam (1 - t), lam^β • x)` fails at some point of that
  cylinder.

Why it matters: this theorem selects schedules whose named fields have the properties of
Theorem 1.1 at every positive viscosity, so for them the clauses about the velocity carry
information about the construction. The separate schedule theorems of this folder also apply
to schedules for which those properties are not established. The schedule is an existential
witness, one for every `lower` and `G`: the statement is about these flows, not about every
flow with the properties of Theorem 1.1.

Idea of the proof: `a₀ > 0` is part of `QuantitativeProperties`; with the ratio `3` the
schedule is strictly increasing (`strictMono_of_three_mul_le`); then
`coreIsBase_scheduleVelocity`, `scheduleVelocity_not_selfSimilarOn` and
`scheduleVelocity_not_discreteOn` apply. -/
@[answers zoom : construction]
theorem breakdown_not_selfSimilar :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (lower : ℕ) (G : ℕ → ℕ → ℕ), ∃ a : ℕ → ℕ,
      lower ≤ a 0 ∧ (∀ j, G j (a j) ≤ a (j + 1)) ∧ (∀ j, 3 * a j ≤ a (j + 1)) ∧
      StrictMono a ∧ 0 < a 0 ∧
      ∀ ν : ℝ, 0 < ν →
        (∃ (f : VelocityField) (K : Set ℝ^3),
          NavierStokesR3.ProblemStatement.CandidateProperties ν (scheduleVelocity ν a)
            (schedulePressure ν a) f K) ∧
        (∀ (f : VelocityField) (K : Set ℝ^3),
          NavierStokesR3.ProblemStatement.CandidateProperties ν (scheduleVelocity ν a)
            (schedulePressure ν a) f K →
          ¬ Nonempty (NavierStokesR3.ProblemStatement.GlobalFiniteEnergySolution ν f) ∧
          QuantitativeProperties ν (a 0) C (scheduleVelocity ν a) (schedulePressure ν a) f) ∧
        CoreIsBase ν (scheduleVelocity ν a) ∧
        (∀ (α β : ℝ) (U : ℝ^3 → ℝ^3) (T ρ : ℝ), T < 1 → 0 < ρ →
          ¬ SelfSimilarOn (scheduleVelocity ν a) α β U (cylinder T ρ)) ∧
        ∀ lam α β T ρ : ℝ, 0 < lam → lam ≠ 1 → T < 1 → 0 < ρ →
          ¬ DiscreteOn (scheduleVelocity ν a) lam α β (cylinder T ρ) := by
  obtain ⟨C, hC, h⟩ := NavierStokesR3.breakdown_quantitative
  refine ⟨C, hC, fun lower G ↦ ?_⟩
  obtain ⟨a, hlow, hG, h3, hall⟩ := h lower G
  -- the first scale is positive: read it from the properties at viscosity one
  have h0 : 0 < a 0 := by
    obtain ⟨⟨f, K, hc⟩, hq⟩ := hall 1 one_pos
    exact (hq f K hc).2.large.1
  have hmono := strictMono_of_three_mul_le h0 h3
  exact ⟨a, hlow, hG, h3, hmono, h0, fun ν hν ↦ ⟨(hall ν hν).1, (hall ν hν).2,
    coreIsBase_scheduleVelocity hmono h0 hν,
    fun α β U T ρ hT hρ ↦ scheduleVelocity_not_selfSimilarOn hmono h0 hν α β U hT hρ,
    fun lam α β T ρ hl hl1 hT hρ ↦ scheduleVelocity_not_discreteOn hmono h0 hν hl hl1 α β hT hρ⟩⟩

end NavierStokes.SelfSimilar
