/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import Core.Geometry.EuclideanNotation
import NavierStokes.Actual.Iteration.Candidate.Assembly
import NavierStokes.Comparator.Bridge.Paper
import NavierStokes.Comparator.Bridge.Periodic
import NavierStokes.Iteration.Candidate.Consequences
import NavierStokes.Periodic.Paper.Comparator
import NavierStokes.R3.Candidate.SelectedCompact
import NavierStokes.R3.Comparison.FiniteEnergyComparison
import NavierStokes.R3.Theorem

-- OpenAI's sources state no copyright holder (see NOTICE), so the header above has no copyright
-- line in Mathlib's form.
set_option linter.style.header false

/-!
# Navier–Stokes Comparator submission: options (C) and (D)

The two theorems below restate the project's breakdown results under the
reference names and quantifiers of the Clay problem options (C) and (D). The
whole-space statement comes from Theorem 1.1 of the paper, and the periodic
statement from Corollary 10.6. In both cases the initial velocity is zero. The
whole-space force is the smooth, compactly supported force of the construction;
the periodic force is smooth, spatially periodic and supported in a bounded
time interval.
The adapters import `NavierStokes.Comparator.Definitions`, an independent copy
of the reference definitions, and never the challenge module.
-/

namespace NavierStokes.Comparator

open scoped Core

/-- (C) Whole-space breakdown for each prescribed positive viscosity (paper,
Theorem 1.1). Smooth, divergence-free initial data and a smooth force with
rapidly decaying derivatives can be chosen so that no global smooth solution
has finite, uniformly bounded energy. The witnesses are the zero datum and the
compactly supported force of the construction; both may depend on `nu`. -/
theorem navier_stokes_breakdown_R3 (nu : ℝ) (hnu : nu > 0) :
    ∃ (u₀ : ℝ³ → ℝ³) (f : ℝ³ → ℝ → ℝ³),
    InitialVelocityConditionDecay u₀ ∧ ForceConditionDecay f ∧
    ¬ (∃ v p, NavierStokesExistenceAndSmoothnessRn nu u₀ f v p) := by
  obtain ⟨u, p, f, K, h, hglobal⟩ := NavierStokesR3.breakdown nu hnu
  exact NavierStokesR3.comparator_of_breakdown h hglobal

/-- (D) Periodic breakdown for each prescribed positive viscosity (paper,
Corollary 10.6). Smooth periodic initial data and forcing can be chosen with no
global smooth solution whose velocity and pressure are both periodic. All
space-time derivatives of the force decay rapidly in time, uniformly in space.
The witnesses are the zero datum and the periodized force of the construction;
both may depend on `nu`. -/
theorem navier_stokes_breakdown_periodic (nu : ℝ) (hnu : nu > 0) :
    ∃ (u₀ : ℝ³ → ℝ³) (f : ℝ³ → ℝ → ℝ³),
    InitialVelocityConditionPeriodic u₀ ∧ ForceConditionPeriodic f ∧
    ¬ (∃ v p, NavierStokesExistenceAndSmoothnessPeriodic nu u₀ f v p) := by
  obtain ⟨u, p, f, K, h, hglobal⟩ := PeriodicPaper.periodic_corollary nu hnu
  exact ComparatorBridge.option_D_of_paper_candidate h hglobal

end NavierStokes.Comparator

set_option linter.hashCommand false

/--
info: 'NavierStokes.Comparator.navier_stokes_breakdown_R3' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms NavierStokes.Comparator.navier_stokes_breakdown_R3

/--
info: 'NavierStokes.Comparator.navier_stokes_breakdown_periodic' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms NavierStokes.Comparator.navier_stokes_breakdown_periodic
