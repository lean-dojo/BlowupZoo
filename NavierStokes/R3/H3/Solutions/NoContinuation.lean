/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.R3.H3.Solutions.StrongSolution

/-!
# Whole-space H³ blowup and the exclusion of H³ continuation

The flow of Theorem 1.1 has unbounded speed as `t ↑ 1`. Since the sup norm of a
compactly supported smooth field is bounded by its H³ norm, the H³ norm of the
velocity is also unbounded near time one. Any H³
curve on `[0, 1]` that agrees with the flow before time one has uniformly bounded
speed, so no such continuation exists (`candidate_no_h3_continuation`). The same
holds for any strong H³ solution with the same force, zero datum and a lifespan
beyond one (`candidate_no_strongH3_extension`). The argument uses the weak H³
jets of `StrongSolutionOnIcc`, not C∞ regularity.

## Main results

* `candidate_no_h3_continuation`: no `H³` curve on `[0, 1]` agrees with the flow before one.
* `candidate_no_strongH3_extension`: no strong `H³` solution extends the flow past one.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  The proof of Theorem 1.1 in Section 10.4, second paragraph: no `H³` continuation.
-/

noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff Topology

namespace NavierStokesR3.H3Embedding

open ProblemStatement H3Comparison
open NavierStokes.PeriodicUniqueness (slab)

/-- Any H³-continuous extension through time one would uniformly bound the
pre-singular velocity, contradicting the proved speed blowup. -/
private theorem candidate_no_h3_continuation {ν : ℝ} {u v : VelocityField} {p : PressureField}
    {f : VelocityField} {K : Set ℝ^3} (h : CandidateProperties ν u p f K)
    (hv : H3Curve v (Icc (0 : ℝ) 1))
    (hagrees : ∀ t ∈ Ico (0 : ℝ) 1, ∀ x : ℝ^3, u (t, x) = v (t, x)) : False := by
  obtain ⟨B, hB⟩ := hv.uniform_speed_bound
  have hpos : 0 < max B 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  obtain ⟨t, x, ht, _, hlarge⟩ := h.speed_unbounded (max B 1) hpos 1 zero_lt_one
  rw [hagrees t ⟨ht.1.le, ht.2⟩ x] at hlarge
  exact (not_lt_of_ge ((hB t ⟨ht.1.le, ht.2.le⟩ x).trans (le_max_left B 1))) hlarge

/-- No strong H³ solution with the same force and zero datum and a lifespan
beyond one agrees with the flow before time one. -/
theorem candidate_no_strongH3_extension {ν : ℝ} {u v : VelocityField}
    {p q : PressureField} {f : VelocityField} {K : Set ℝ^3}
    (h : CandidateProperties ν u p f K) {T : ℝ} (hT : 1 < T)
    (hv : StrongH3Solution ν f (fun _ ↦ 0) T v q)
    (hagrees : ∀ t ∈ Ico (0 : ℝ) 1, ∀ x : ℝ^3, u (t, x) = v (t, x)) : False := by
  let S : ℝ := (1 + T) / 2
  have hS : 1 < S := by dsimp [S]; linarith
  have hST : S < T := by dsimp [S]; linarith
  have hs := hv.onShorterInterval S ⟨zero_lt_one.trans hS, hST⟩
  exact candidate_no_h3_continuation h (hs.curve.restrict
    (fun t ht ↦ ⟨ht.1, ht.2.trans hS.le⟩)) hagrees

end NavierStokesR3.H3Embedding

end
