/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.R3.H3.Solutions.NoContinuation
import NavierStokes.R3.H3.Solutions.CandidateUniqueness
import NavierStokes.R3.Theorem

-- OpenAI's sources state no copyright holder (see NOTICE), so the header above has no copyright
-- line in Mathlib's form.
set_option linter.style.header false

/-!
# Exact maximal strong H³ lifespan on ℝ³

The flow of Theorem 1.1 is a maximal strong H³ solution
with lifespan exactly one. Competing solutions have weak H³ jets, an L² time
derivative, the same force and zero initial velocity. Uniqueness (`candidate_unique_on_Icc_h3`)
makes every competitor agree with the flow before time one. The no-continuation
result `candidate_no_strongH3_extension` then bounds every
lifespan by one, and the flow itself extends any shorter solution. The main
result, `theorem_1_1_with_maximalH3`, adds these two facts to Theorem 1.1.

## Main definitions

* `IsMaximalStrongH3Solution`: a strong `H³` solution with no strong `H³` extension.
* `admissibleH3Lifespans`: the lifespans of strong `H³` solutions with given data.

## Main results

* `candidate_is_maximal_strongH3`: the flow is maximal with lifespan one.
* `candidate_admissibleH3Lifespans`: the admissible lifespans are exactly `(0, 1]`.
* `theorem_1_1_with_maximalH3`: Theorem 1.1 with the maximal lifespan.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  The proof of Theorem 1.1 in Section 10.4, second paragraph: the maximal interval `[0, 1)`.
-/

noncomputable section

open Set

namespace NavierStokesR3.H3Comparison

open ProblemStatement H3Embedding
open NavierStokes.MaximalLifespan (VelocityAgreesOn)

/-- Restrict a strong H³ solution to a shorter positive lifespan. -/
private def StrongH3Solution.restrict {ν T S : ℝ} {f u : VelocityField} {p : PressureField}
    {initial : ℝ^3 → ℝ^3} (h : StrongH3Solution ν f initial T u p)
    (hS : 0 < S) (hST : S ≤ T) : StrongH3Solution ν f initial S u p where
  lifespan_pos := hS
  initial_velocity := h.initial_velocity
  onShorterInterval := fun R hR ↦ h.onShorterInterval R ⟨hR.1, hR.2.trans_le hST⟩

/-- `u` extends past `T`: some strong H³ solution with the same force and datum
has a longer lifespan and agrees with `u` on `[0, T)`. -/
def HasStrongH3Extension (ν : ℝ) (f : VelocityField) (initial : ℝ^3 → ℝ^3)
    (T : ℝ) (u : VelocityField) : Prop :=
  ∃ S : ℝ, ∃ v : VelocityField, ∃ q : PressureField,
    T < S ∧ Nonempty (StrongH3Solution ν f initial S v q) ∧ VelocityAgreesOn T u v

/-- `(u, p)` is a strong H³ solution on `[0, T)` with no strong H³ extension, in the strong
(weak-jet) H³ class of `StrongH3Solution`. -/
def IsMaximalStrongH3Solution (ν : ℝ) (f : VelocityField) (initial : ℝ^3 → ℝ^3)
    (T : ℝ) (u : VelocityField) (p : PressureField) : Prop :=
  Nonempty (StrongH3Solution ν f initial T u p) ∧ ¬HasStrongH3Extension ν f initial T u

/-- The set of lifespans `T` for which a strong H³ solution with the given force
and datum exists. -/
def admissibleH3Lifespans (ν : ℝ) (f : VelocityField) (initial : ℝ^3 → ℝ^3) : Set ℝ :=
  {T | ∃ u : VelocityField, ∃ p : PressureField, Nonempty (StrongH3Solution ν f initial T u p)}

/-- Any strong H³ solution with the same force and zero datum agrees with the
flow before the smaller of the two lifespans. -/
private theorem candidate_agrees_with_strongH3 {ν T : ℝ} {u v : VelocityField}
    {p q : PressureField} {f : VelocityField} {K : Set ℝ^3}
    (hν : 0 < ν) (h : CandidateProperties ν u p f K)
    (hv : StrongH3Solution ν f (fun _ ↦ 0) T v q) :
    VelocityAgreesOn (min 1 T) u v := by
  intro t ht x
  by_cases ht0 : t = 0
  · rw [ht0, h.zero_initial_velocity, hv.initial_velocity]
  · have htpos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
    have ht1 : t < 1 := (lt_min_iff.mp ht.2).1
    have htT : t < T := (lt_min_iff.mp ht.2).2
    exact candidate_unique_on_Icc_h3 hν h ht1 (hv.onShorterInterval t ⟨htpos, htT⟩)
      hv.initial_velocity t ⟨ht.1, le_rfl⟩ x

/-- No strong H³ solution with the same force and zero datum lives past one. -/
private theorem candidate_strongH3_lifespan_le_one {ν T : ℝ} {u v : VelocityField}
    {p q : PressureField} {f : VelocityField} {K : Set ℝ^3}
    (hν : 0 < ν) (h : CandidateProperties ν u p f K)
    (hv : StrongH3Solution ν f (fun _ ↦ 0) T v q) : T ≤ 1 := by
  by_contra hn
  have hT : 1 < T := lt_of_not_ge hn
  apply candidate_no_strongH3_extension h hT hv
  simpa only [VelocityAgreesOn, min_eq_left hT.le] using candidate_agrees_with_strongH3 hν h hv

/-- The flow is a maximal strong H³ solution with lifespan one. -/
private theorem candidate_is_maximal_strongH3 {ν : ℝ} {u : VelocityField}
    {p : PressureField} {f : VelocityField} {K : Set ℝ^3}
    (hν : 0 < ν) (h : CandidateProperties ν u p f K) :
    IsMaximalStrongH3Solution ν f (fun _ ↦ 0) 1 u p := by
  refine ⟨⟨candidateStrongH3Solution h⟩, ?_⟩
  rintro ⟨S, v, q, hS, ⟨hv⟩, _⟩
  exact (not_lt_of_ge (candidate_strongH3_lifespan_le_one hν h hv)) hS

/-- The admissible strong H³ lifespans for the force and zero datum are exactly
`(0, 1]`. -/
private theorem candidate_admissibleH3Lifespans {ν : ℝ} {u : VelocityField}
    {p : PressureField} {f : VelocityField} {K : Set ℝ^3}
    (hν : 0 < ν) (h : CandidateProperties ν u p f K) :
    admissibleH3Lifespans ν f (fun _ ↦ 0) = Ioc (0 : ℝ) 1 := by
  ext T
  constructor
  · rintro ⟨v, q, ⟨hv⟩⟩
    exact ⟨hv.lifespan_pos, candidate_strongH3_lifespan_le_one hν h hv⟩
  · intro hT
    exact ⟨u, p, ⟨(candidateStrongH3Solution h).restrict hT.1 hT.2⟩⟩

/-- Theorem 1.1 with the maximal lifespan: for every positive viscosity the flow
of Theorem 1.1 is a maximal strong H³ solution, and the admissible strong H³
lifespans are exactly `(0, 1]`. -/
theorem theorem_1_1_with_maximalH3 (ν : ℝ) (hν : 0 < ν) :
    ∃ u : VelocityField, ∃ p : PressureField, ∃ f : VelocityField, ∃ K : Set ℝ^3,
      CandidateProperties ν u p f K ∧ ¬Nonempty (GlobalFiniteEnergySolution ν f) ∧
      IsMaximalStrongH3Solution ν f (fun _ ↦ 0) 1 u p ∧
      admissibleH3Lifespans ν f (fun _ ↦ 0) = Ioc (0 : ℝ) 1 := by
  obtain ⟨u, p, f, K, hc, hg⟩ := NavierStokesR3.theorem_1_1 ν hν
  exact ⟨u, p, f, K, hc, hg, candidate_is_maximal_strongH3 hν hc,
    candidate_admissibleH3Lifespans hν hc⟩

end NavierStokesR3.H3Comparison

end
