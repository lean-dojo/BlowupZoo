/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
import NavierStokes.R3.Candidate.Breakdown
import NavierStokes.R3.Scaling.Viscosity
import Questions.NavierStokes

/-!
# No global solution, at every positive viscosity

## Motivation

Question `force` (Hou's second question; thought experiment `relax`): does the force of a flow
with the properties of Theorem 1.1 have a global smooth solution of bounded energy from rest, at
the viscosity of the flow? This module answers no, for every viscosity `ν > 0` and every such
flow. The default library has this statement at viscosity one
(`NavierStokesR3.ProblemStatement.CandidateProperties.no_global_solution_one`).

## The idea

Multiply lengths and velocities by the factor `1 / √ν`. This is the dilation (10.22) of the paper
read backwards, and it turns the equations at viscosity `ν` into the equations at viscosity one.
It takes a flow with the properties of Theorem 1.1 at viscosity `ν` to such a flow at viscosity
one, and a global smooth solution of bounded energy for the force of the first flow to one for the
force of the second. At viscosity one there is no such solution. By the comparison lemma of the
paper (Lemma 10.5) it would equal the flow before time one. But the speed of the flow is unbounded
on a compact set, and a velocity that is smooth for all times is bounded there.

## Main results

* **all** `NavierStokesR3.ProblemStatement.CandidateProperties.no_global_solution`: for every
  viscosity `ν > 0`, all fields `u`, `p`, `f` and every set `K` with the properties of Theorem 1.1
  at viscosity `ν` (`NavierStokesR3.ProblemStatement.CandidateProperties ν u p f K`), the
  equations at viscosity `ν` with the force `f` have no global smooth solution of uniformly
  bounded energy from rest: the type `GlobalFiniteEnergySolution ν f` is empty.

## Relations

* Generalizes `NavierStokesR3.ProblemStatement.CandidateProperties.no_global_solution_one` of the
  default library from viscosity one to every `ν > 0`. That theorem is the last step of the proof
  here.
* Uses the dilation of `NavierStokes.R3.Scaling.Viscosity`: its lemma `rescale_candidate` for
  the flow and `NavierStokesR3.ViscosityScaling.rescaleGlobalSolution` for the solution.
* `NavierStokesR3.breakdown` has the same conclusion for the fields that it constructs. The
  statement here is for every flow with the properties of Theorem 1.1.
* Used later: `NavierStokesR3.RefinedProperties.exists_compressed`
  (`NavierStokes.Robustness.Rescaling`), `NavierStokesR3.breakdown_quantitative` and
  `NavierStokesR3.ProblemStatement.CandidateProperties.exists_force_family`
  (`NavierStokes/Quantitative/`), `NavierStokesR3.BlowupAt.no_global_solution`
  (`NavierStokes.Relax.Scaling`), and theorems of `NavierStokes/Experiments/`.

## What stays open

The statement is about the force of fields that have the properties of Theorem 1.1. That such
fields exist for every `ν > 0` is part of `NavierStokesR3.breakdown`. Nothing is said about
another force, about the same force at another viscosity, about solutions with another initial
velocity, or about solutions without a uniform energy bound.

## Implementation notes

The statement belongs next to `CandidateProperties.no_global_solution_one` in
`NavierStokes.R3.Candidate.Breakdown`. It is kept in this file because this library may not
change that module. The proof takes the fields and a global solution back to viscosity one with
the dilation (10.22) read backwards: `rescale_candidate`, a lemma of
`NavierStokes.R3.Scaling.Viscosity`, and `ViscosityScaling.rescaleGlobalSolution`. Apart from
`Questions.NavierStokes` (the names of the questions, for the tag `answers`), the file imports
only modules of the default library, so a library can import it without the other modules of
this folder.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  The proof of Theorem 1.1 in Section 10.4: third paragraph (no global solution at viscosity
  one) and fourth paragraph (the rescaling (10.22)).
-/

namespace NavierStokesR3

open ProblemStatement ViscosityScaling

/-- **No global solution at every positive viscosity.** For every viscosity `ν > 0` and all
fields with the properties of Theorem 1.1 at viscosity `ν`, there is no global smooth solution of
uniformly bounded energy, from rest, for the force, at viscosity `ν`. At viscosity one this is
`CandidateProperties.no_global_solution_one`; the spatial rescaling (10.22), read backwards
(factor `1 / √ν`), takes the fields and a global solution back to viscosity one.

Why it matters: `NavierStokesR3.breakdown` excludes a global solution for the force of the
fields that it constructs. With this statement every theorem that gives a flow with the
properties of Theorem 1.1 at a viscosity `ν > 0` also excludes one for the force of that flow.
Proof idea: the rescaled fields have the properties of Theorem 1.1 at viscosity
`(1 / √ν)² ν = 1`, and the rescaled solution is a global solution for their force, which the
statement at viscosity one excludes. -/
@[answers force : all]
theorem ProblemStatement.CandidateProperties.no_global_solution {ν : ℝ} {u f : VelocityField}
    {p : PressureField} {K : Set ℝ^3} (hν : 0 < ν) (hc : CandidateProperties ν u p f K) :
    ¬ Nonempty (GlobalFiniteEnergySolution ν f) := by
  rintro ⟨v⟩
  have ha : 0 < (Real.sqrt ν)⁻¹ := inv_pos.2 (Real.sqrt_pos.2 hν)
  have hcoef : (Real.sqrt ν)⁻¹ ^ 2 * ν = 1 := by
    rw [inv_pow, Real.sq_sqrt hν.le, inv_mul_cancel₀ hν.ne']
  have h1 := rescale_candidate hc ha
  rw [hcoef] at h1
  exact h1.no_global_solution_one
    ⟨by simpa only [hcoef] using rescaleGlobalSolution v (Real.sqrt ν)⁻¹ ha.ne'⟩

end NavierStokesR3
