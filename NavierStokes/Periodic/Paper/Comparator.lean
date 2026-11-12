/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.Periodic.Solution.ComparatorSolution

/-!
# The periodic paper theorem implies the exact comparator statement

Corollary 10.6 gives the periodic breakdown alternative (D) of the problem
statement. The force in this adapter is the candidate's force, with its argument
order changed from `(time, space)` to `(space, time)`. Neither viscosity nor time
is rescaled. The smooth periodic force has compact support in future time, which
supplies all decay estimates required by the comparator.

## Main results

* `forceConditionPeriodic_of_paper_candidate`: the candidate force meets the comparator's
  force conditions.
* `option_D_of_paper_candidate`: a periodic paper candidate gives alternative (D).

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Corollary 10.6.
* C. L. Fefferman, *Existence and smoothness of the Navier–Stokes equation*, Clay Mathematics
  Institute, [PDF](https://www.claymath.org/wp-content/uploads/2022/06/navierstokes.pdf).
  Statement (D), with the force conditions (8) and (9).
-/

noncomputable section

namespace NavierStokes.ComparatorBridge

open Set ProblemStatement

/-- The force of a periodic paper candidate meets the comparator's full
periodic force condition, including all derivative decay estimates. -/
private theorem forceConditionPeriodic_of_paper_candidate {ν : ℝ}
    {u f : VelocityField} {p : PressureField} {K : Set ℝ^3}
    (h : PeriodicPaper.CandidateProperties ν u p f K) :
    Comparator.ForceConditionPeriodic (toComparator f) :=
  forceConditionPeriodic_of_decay h.force_smooth.contDiffOn h.force_periodic
    (CandidateConsequences.futureJet_decay h.force_smooth.contDiffOn
      h.force_periodic h.force_time_support)

/-- The exact comparator conditions and exclusion hold for the same force as
the periodic paper candidate and the same viscosity. -/
private theorem option_D_same_force_of_paper_candidate {ν : ℝ}
    {u f : VelocityField} {p : PressureField} {K : Set ℝ^3}
    (h : PeriodicPaper.CandidateProperties ν u p f K)
    (hno : ¬ Nonempty (PeriodicPaper.GlobalSmoothSolution ν f)) :
    Comparator.InitialVelocityConditionPeriodic (fun _ : ℝ^3 ↦ (0 : ℝ^3)) ∧
      Comparator.ForceConditionPeriodic (toComparator f) ∧
      ¬ (∃ v q, Comparator.NavierStokesExistenceAndSmoothnessPeriodic ν
        (fun _ ↦ 0) (toComparator f) v q) := by
  refine ⟨zero_initial_condition, forceConditionPeriodic_of_paper_candidate h, ?_⟩
  rintro ⟨v, q, hv⟩
  exact hno ⟨periodicPaperSolutionOfComparator hv⟩

/-- A periodic paper candidate and its global-solution exclusion imply option
(D), with exactly the comparator's existential quantifiers. -/
theorem option_D_of_paper_candidate {ν : ℝ}
    {u f : VelocityField} {p : PressureField} {K : Set ℝ^3}
    (h : PeriodicPaper.CandidateProperties ν u p f K)
    (hno : ¬ Nonempty (PeriodicPaper.GlobalSmoothSolution ν f)) :
    ∃ (u₀ : ℝ^3 → ℝ^3) (g : ℝ^3 → ℝ → ℝ^3),
      Comparator.InitialVelocityConditionPeriodic u₀ ∧ Comparator.ForceConditionPeriodic g ∧
      ¬ (∃ v q, Comparator.NavierStokesExistenceAndSmoothnessPeriodic ν u₀ g v q) :=
  ⟨fun _ ↦ 0, toComparator f, option_D_same_force_of_paper_candidate h hno⟩

end NavierStokes.ComparatorBridge
