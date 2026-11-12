/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.Outline
import NavierStokes.R3.Energy.IntegratedDissipation

-- OpenAI's sources state no copyright holder (see NOTICE), so the header above has no copyright
-- line in Mathlib's form.
set_option linter.style.header false

/-!
# Theorem 1.1: whole-space forced Navier–Stokes blowup

`theorem_1_1` states Theorem 1.1 as `ProblemStatement.breakdownStatement`. It drops the rest clause
from `theorem_1_1_with_initial_rest`, which `NavierStokes.Outline` proves from the steps of the
proof: Proposition 10.1 and Lemma 10.3 give the viscosity-one fields, with the uniform energy
bound of Lemma 10.4; Lemma 10.5 excludes a global smooth solution of bounded energy with the
same force and datum; and the rescaling (10.22) moves both facts to every viscosity `ν > 0`
without changing the singular time. The energy and dissipation bounds of Lemma 10.4 are added
in `theorem_1_1_with_dissipation`.

## Main results

* `theorem_1_1`: Theorem 1.1 at every positive viscosity.
* `theorem_1_1_with_dissipation`: the same, with the energy conclusions of Lemma 10.4.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Theorem 1.1, with its proof in Section 10.4.
-/

noncomputable section

open Set MeasureTheory

namespace NavierStokesR3

open ProblemStatement ViscosityScaling

/-- Theorem 1.1 of the paper. For every viscosity `ν > 0` there are a smooth force with
compact support in space and in positive time, a compact set `K`, and smooth velocity and
pressure fields supported in `K` that solve the forced Navier–Stokes equations on `[0, 1)` from
zero initial velocity, with bounded energy and unbounded speed as `t ↑ 1`. No global smooth
solution with the same force and zero datum has uniformly bounded kinetic energy. The
viscosity-one construction is transported to viscosity `ν` by the rescaling (10.22). -/
theorem theorem_1_1 : ProblemStatement.breakdownStatement := by
  intro ν hν
  obtain ⟨u, p, f, K, hc, hg, _⟩ := theorem_1_1_with_initial_rest ν hν
  exact ⟨u, p, f, K, hc, hg⟩

/-- Theorem 1.1 and all energy conclusions of Lemma 10.4 hold for the same
constructed fields. Total dissipation is explicitly integrable up to time one. -/
theorem theorem_1_1_with_dissipation (ν : ℝ) (hν : 0 < ν) :
    ∃ u : VelocityField, ∃ p : PressureField, ∃ f : VelocityField, ∃ K : Set ℝ^3,
      CandidateProperties ν u p f K ∧
      ¬ Nonempty (GlobalFiniteEnergySolution ν f) ∧
      IntervalIntegrable (CompactEnergy.l2Norm f) volume 0 1 ∧
      IntegrableOn (CompactEnergy.dissipation u) (Ico (0 : ℝ) 1) ∧
      (∀ T ∈ Ico (0 : ℝ) 1,
        CompactEnergy.l2Sq u T +
          2 * ν * (∫ t in (0 : ℝ)..T, CompactEnergy.dissipation u t) ≤
            (CompactEnergy.cumulativeForceNorm f T) ^ 2) ∧
      2 * ν * (∫ t in Ico (0 : ℝ) 1, CompactEnergy.dissipation u t) ≤
        (CompactEnergy.cumulativeForceNorm f 1) ^ 2 := by
  obtain ⟨u, p, f, K, hc, hg⟩ := theorem_1_1 ν hν
  exact ⟨u, p, f, K, hc, hg, CompactEnergy.candidate_energy_estimates hν hc⟩

end NavierStokesR3
