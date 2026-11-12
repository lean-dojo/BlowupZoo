/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.R3.Comparison.FiniteEnergyComparison

/-!
# A compact singular candidate excludes a global finite-energy solution

This is the third paragraph of the proof of Theorem 1.1. Lemma 10.5 identifies a global
smooth solution of bounded energy with the candidate before time one. The candidate's
fixed compact spatial support confines its unbounded speed to a compact spacetime set, on
which the global smooth velocity is bounded.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  The proof of Theorem 1.1 in Section 10.4, third paragraph.
-/

noncomputable section

open Set
open scoped ContDiff

namespace NavierStokesR3.ProblemStatement

/-- No velocity smooth on the closed future half-space agrees with the flow
before time one: it would be bounded on the compact set `[0, 1] × K`, while the
speed of the flow is unbounded there. -/
private theorem CandidateProperties.not_global_agreement {ν : ℝ}
    {u : VelocityField} {p : PressureField} {f : VelocityField} {K : Set ℝ^3}
    (h : CandidateProperties ν u p f K) {v : VelocityField}
    (hv : ContDiffOn ℝ ∞ v futureDomain) :
    ¬ (∀ t ∈ Ico (0 : ℝ) 1, ∀ x, u (t, x) = v (t, x)) := by
  refine h.speed_unbounded.not_agree_of_compact h.support_compact (fun t ht x hx ↦ ?_) hv
  by_contra hz
  exact hx (h.velocity_support t ht (subset_tsupport _ hz))

/-- At viscosity one, no global smooth solution with the candidate's force, zero initial
velocity and a uniform energy bound exists. -/
theorem CandidateProperties.no_global_solution_one
    {u : VelocityField} {p : PressureField} {f : VelocityField} {K : Set ℝ^3}
    (h : CandidateProperties 1 u p f K) :
    ¬ Nonempty (GlobalFiniteEnergySolution 1 f) := by
  rintro ⟨v⟩
  exact h.not_global_agreement v.velocity_smooth
    (WholeSpaceUniqueness.candidate_global_agrees_before_one h v)

end NavierStokesR3.ProblemStatement
