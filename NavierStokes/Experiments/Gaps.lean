/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
import NavierStokes.Quantitative.Theorem
import Questions.NavierStokes

/-!
# Schedules with gaps at every positive viscosity

## Motivation

For which cutoff schedules and which viscosities does every admissible force of the fields of
the construction have the quantitative properties, and with them the failure of analyticity at
the singular point? This belongs to question `analytic` (Hou's third question: could this blowup
be built with a real-analytic force?) and to the thought experiment `analytic-force` of the
site; the thought experiment `no-force` (remove the force) quotes the same statement.

The two experiments quote two theorems about the force of the stage fields of the proof of
Theorem 1.1, summed with a schedule `a` of cutoff scales that has gaps:
`NavierStokes.GappedFlow.exists_oscillation_of_gaps` (viscosity one, every admitted schedule
with ratios `γ > 2` above thresholds of its stages) and
`NavierStokesR3.breakdown_quantitative` (every viscosity `ν > 0`, the schedules of its proof).
This file combines the two quantifiers, for the pressure of the construction.

## The idea

The lower bound for the force, an oscillation in the angle in every late band, is proved at
viscosity one for every admitted schedule with gaps above stage thresholds. Three facts carry it to
every viscosity and every force. For an admitted schedule the oscillation is the only quantitative
property that needs the gaps; the others hold without them. The rescaling (10.22) of the paper takes
the fields and the force from viscosity one to a viscosity `ν > 0` and keeps every property. And
with the velocity and the pressure fixed, the properties do not depend on the force: a force
with the properties of Theorem 1.1 is the residual of the fields before the singular time,
where the lower bounds are, and it is flat at the singular point by continuity. In Lean the
three facts are `NavierStokesR3.QuantitativeProperties.of_flow`, `at_viscosity` and
`of_candidate`.

## Main results

* **family** `NavierStokes.Experiments.Gaps.exists_quantitative_of_gaps`: there is `C ≥ 1` such
  that for every ratio `γ > 2` there are thresholds `N J` with the following property. Let `a`
  be a schedule that the summation admits (`GappedFlow.Flow` with some force) with
  `2^(N J) ≤ a_J` and `γ a_J ≤ a_(J+1)` for all `J`. Then for every viscosity `ν > 0` the fields
  `scheduleVelocity ν a`, `schedulePressure ν a` have the properties of Theorem 1.1 with some
  force, and every force that gives them these properties has no global smooth solution of
  bounded energy from rest and has `NavierStokesR3.QuantitativeProperties ν (a 0) C`. So no
  such force is real-analytic at the singular point, or of a Gevrey class near it
  (`NavierStokesR3.QuantitativeProperties.force_not_gevrey_and_not_analytic`).
* **construction** `NavierStokes.Experiments.Gaps.exists_schedule_of_gaps`: for every `γ`, all
  thresholds, every lower bound and every gap function such a schedule exists. So the first
  statement has instances.

## Relations

* `exists_quantitative_of_gaps` only combines
  `NavierStokes.GappedFlow.exists_oscillation_of_gaps`,
  `NavierStokesR3.QuantitativeProperties.of_flow`,
  `NavierStokesR3.QuantitativeProperties.at_viscosity`,
  `NavierStokesR3.QuantitativeProperties.of_candidate` and
  `NavierStokesR3.ViscosityScaling.candidate_at_viscosity`. The absence of a global solution is
  `NavierStokesR3.ProblemStatement.CandidateProperties.no_global_solution`, for every flow of
  the class. `exists_schedule_of_gaps` is `NavierStokes.GappedFlow.exists_flow_of_gaps` at the
  budget and the threshold of the construction.
* `NavierStokesR3.breakdown_quantitative` is the first statement for the schedules of its
  proof: it follows from `exists_quantitative_of_gaps` with `γ = 3` and a schedule of
  `exists_schedule_of_gaps`. This file does not state the link as a theorem.
* Every pressure. The quantitative properties are about the force of the velocity and the
  pressure of the construction: the radial component of that force oscillates in the angle,
  and this changes with the pressure. The folder `NavierStokes/ForceCurl` (library
  `NavierStokesForceCurl`, not imported by this file) treats the same velocity formula at
  positive viscosity. For admitted schedules that satisfy its own stage bounds and its gap
  condition it proves lower bounds for the spatial curl of the force in the bands and excludes
  every Gevrey class at the singular point, jointly in time and space, for every admissible
  pressure and force; and for every pressure whose space slices are `C²` on a backward cylinder
  below the singular point the residual of the velocity with that pressure is not zero
  somewhere on the cylinder, so with no pressure is the velocity an unforced local singularity
  there (`NavierStokes.ForceCurl.exists_not_gevreyAt_of_gaps`). By the lower bounds for the
  curl, no admissible force of such a velocity vanishes, or is a gradient, on such a cylinder.
  This file does not state that again. The stage bounds of the two theorems are chosen
  separately; a schedule above both satisfies both.
* What this file keeps is the whole quantitative bundle for every schedule that satisfies its
  hypotheses; the other folder states that bundle for one schedule for each requested lower
  bound and gap function.
* `NavierStokes.Experiments.FlatAverage.exists_angularAverage_ne` shows that the angular
  average changes a force with the quantitative properties. No module imports this one.

## What stays open

The statements are for the stage fields summed with a schedule whose ratios are bounded away
from `2`, with the pressure of the construction. These gap-dependent conclusions are not
established for the schedule that the proof of `NavierStokesR3.breakdown` selects; its known
ratio bound is only two. It is not a formalization of the argument of Constantin, Ignatova and
Vicol for the construction, which is conditional on structural properties of the fields; here
the hypotheses are the gaps. The thresholds `N J` and the constant `C` come from existence
statements and are not evaluated. The file adds no estimate: the first theorem only combines
the statements named under Relations.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Theorem 1.1; Section 10: the force as the residual of the constructed fields.
-/

noncomputable section

open Set

namespace NavierStokes.Experiments.Gaps

open NavierStokesR3 NavierStokesR3.ProblemStatement NavierStokesR3.ViscosityScaling
open NavierStokes.GappedFlow (LowerOnBands Flow)
open NavierStokes.CorrectionInitialization NavierStokes.SelectedCandidateConstruction

/-! ## Every positive viscosity and every schedule with gaps -/

/-- **The quantitative properties for every schedule with gaps above the stage thresholds, at every
positive viscosity.** There is `C ≥ 1` such that for every ratio `γ > 2` there are thresholds
`N J`, one for each stage, with the following property. Let `a` be a schedule of cutoff scales
that the summation admits, that is with `GappedFlow.Flow` at the budget and the threshold of the
construction for some force `f₀`, and let `2^(N J) ≤ a_J` and `γ a_J ≤ a_(J+1)` for every stage
`J`. Then for every viscosity `ν > 0`:

* some force gives `scheduleVelocity ν a`, `schedulePressure ν a` the properties of Theorem 1.1;
* every force `f` that gives them these properties, with any compact set, has no global smooth
  solution of bounded energy from rest and has `QuantitativeProperties ν (a 0) C`.

`NavierStokesR3.breakdown_quantitative` is this statement for the schedules of its proof. The
quantitative bundle uses the pressure of the construction. For arbitrary admissible pressures
`NavierStokes.ForceCurl.exists_not_gevreyAt_of_gaps`, which is not imported here, has lower
bounds for the curl of the force and the exclusion of the Gevrey classes, under its own stage
thresholds.

Why it matters: the quantitative properties, and with them the failure of analyticity of the
force at the singular point, hold at every viscosity for every admitted schedule above the
thresholds with ratios at least `γ`, not only for the schedules that one proof selects.
Proof idea: the oscillation of the force at viscosity one
(`NavierStokes.GappedFlow.exists_oscillation_of_gaps`) gives the properties at viscosity one
(`NavierStokesR3.QuantitativeProperties.of_flow`). The rescaling carries them to the viscosity
`ν` (`at_viscosity`), and they do not depend on the choice of the force (`of_candidate`). -/
@[answers analytic : family]
theorem exists_quantitative_of_gaps :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ γ : ℝ, 2 < γ → ∃ N : ℕ → ℕ, ∀ (a : ℕ → ℕ) (f₀ : VelocityField),
      Flow selectedBudget selectedThreshold selectedThreshold_geometry a f₀ →
      (∀ J, 2 ^ N J ≤ a J) → (∀ J, γ * (a J : ℝ) ≤ a (J + 1)) → ∀ ν : ℝ, 0 < ν →
        (∃ (f : VelocityField) (K : Set ℝ^3),
          CandidateProperties ν (scheduleVelocity ν a) (schedulePressure ν a) f K) ∧
        ∀ (f : VelocityField) (K : Set ℝ^3),
          CandidateProperties ν (scheduleVelocity ν a) (schedulePressure ν a) f K →
          ¬ Nonempty (GlobalFiniteEnergySolution ν f) ∧
          QuantitativeProperties ν (a 0) C (scheduleVelocity ν a) (schedulePressure ν a) f := by
  obtain ⟨C, hC, hosc⟩ := GappedFlow.exists_oscillation_of_gaps selectedBudget
    selectedThreshold selectedThreshold_geometry
  refine ⟨C, hC, fun γ hγ ↦ ?_⟩
  obtain ⟨N, hN⟩ := hosc γ hγ
  refine ⟨N, fun a f₀ F hlow hgap ν hν ↦ ?_⟩
  obtain ⟨K₀, hc₀⟩ := F.candidate
  have hc₀ν := candidate_at_viscosity hc₀ hν
  have hq₀ν := (QuantitativeProperties.of_flow F (hN a f₀ F hlow hgap)).at_viscosity
    hc₀.force_smooth hν
  exact ⟨⟨_, _, hc₀ν⟩,
    fun f K hc ↦ ⟨hc.no_global_solution hν, hq₀ν.of_candidate hc₀ν hc⟩⟩

/-- **Schedules with gaps exist.** For every ratio `γ`, all thresholds `N J`, every lower bound
and every gap function `G` there is a schedule `a` that the summation admits, with
`lower ≤ a₀`, `G j (a_j) ≤ a_(j+1)`, `2^(N J) ≤ a_J` and `γ a_J ≤ a_(J+1)`.

Why it matters: the hypotheses of `exists_quantitative_of_gaps` can be met, for every ratio and
all thresholds.
Proof idea: this is `NavierStokes.GappedFlow.exists_flow_of_gaps` at the budget and the
threshold of the construction. -/
theorem exists_schedule_of_gaps (γ : ℝ) (N : ℕ → ℕ) (lower : ℕ) (G : ℕ → ℕ → ℕ) :
    ∃ a : ℕ → ℕ, lower ≤ a 0 ∧ (∀ j, G j (a j) ≤ a (j + 1)) ∧ (∀ J, 2 ^ N J ≤ a J) ∧
      (∀ J, γ * (a J : ℝ) ≤ a (J + 1)) ∧
      ∃ f : VelocityField, Flow selectedBudget selectedThreshold selectedThreshold_geometry a f :=
  GappedFlow.exists_flow_of_gaps selectedBudget selectedThreshold selectedThreshold_geometry γ N
    lower G

end NavierStokes.Experiments.Gaps
