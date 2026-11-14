/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.LocalTheory.Limits.Euler

/-!
# Compactness of Euler evolutions from an H³ bound

A sequence of Euler evolutions on a common interval converges to an Euler evolution when it
has a common three-word bound, uniform initial bounds in every Sobolev order, and initial
velocities forming an `L²` Cauchy sequence. The `L²` stability estimate with the Sobolev
gradient bound `3·smoothEmbeddingConstant·M` makes the velocity paths Cauchy. The energy
estimates of §5.1, (5.2), propagate the initial bounds to all orders. The limit is then
built by `limitEvolution`.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 5.1.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Section 16.1.
-/

public section

noncomputable section

namespace EulerOrdinarySobolev

open Set Filter MeasureTheory EulerLpTranslation EulerLpTranslation.SmoothL2Field
  EulerMeanSolenoidal Euler.SmoothSobolev Finset
open scoped ContDiff Topology

/-- The `m`-word energy is at most the word count times the squared tensor norm. -/
theorem wordEnergy_le_tensorNorm (A : SmoothL2Field ℝ^3) (m : ℕ) :
    wordEnergy m A ≤ wordCount m * (tensorNorm m A) ^ 2 := by
  calc
    _ ≤ ∑ n ∈ range (m + 1), ∑ _w : Fin n → Fin 3, (tensorNorm m A) ^ 2 := by
      apply sum_le_sum
      intro n hn
      apply sum_le_sum
      intro w _
      exact pow_le_pow_left₀ (norm_nonneg _) (wordBound_tensorNorm m A n
        (by have := mem_range.mp hn; omega) w) 2
    _ = _ := by
      simp only [sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_pow, Nat.cast_ofNat]
      rw [← sum_mul]
      rfl

namespace Evolution

variable {T : ℝ} {hT : 0 ≤ T}

/-- The field path of an evolution is its velocity path. -/
private theorem fieldPath_eq_velocityPath (U : Evolution T hT) :
    fieldPath U.velocity U.velocity_continuous = U.velocityPath := by
  apply ContinuousMap.ext
  intro t
  exact (U.velocityPath_apply t).symm

/-- Pointwise gradient bound from a uniform `H³` bound, by Sobolev embedding. -/
private theorem gradient_le_h3 (U : Evolution T hT) (M : ℝ)
    (hM : ∀ t, tensorNorm 3 (U.velocity t) ≤ M) (t : Icc (0 : ℝ) T) (x : ℝ^3) :
    ‖fderiv ℝ (U.velocity t).field x‖ ≤ (3 * smoothEmbeddingConstant) * M := by
  have h := real_smooth_fderiv_le_H3 3 (U.velocity t).field (U.velocity t).smooth
    (fun j _ ↦ (U.velocity t).integrable j) x
  rw [← tensorNorm_eq] at h
  exact h.trans (mul_le_mul_of_nonneg_left (hM t)
    (mul_nonneg (by norm_num) smoothEmbeddingConstant_nonneg))

/-- Under a common `H³` bound, `L²` Cauchy initial data give Cauchy velocity paths. -/
theorem cauchyPath_of_initial (V : ℕ → Evolution T hT) (M : ℝ)
    (hM : ∀ k t, tensorNorm 3 ((V k).velocity t) ≤ M)
    (hinit : CauchySeq (fun k ↦ ((V k).velocity ⟨0, le_rfl, hT⟩).toLp)) :
    CauchySeq (fun k ↦ fieldPath (V k).velocity (V k).velocity_continuous) := by
  let K := (3 * smoothEmbeddingConstant) * M
  have hM0 : 0 ≤ M := (tensorNorm_nonneg 3 ((V 0).velocity ⟨0, le_rfl, hT⟩)).trans (hM 0 _)
  have hK0 : 0 ≤ K := mul_nonneg (mul_nonneg (by norm_num) smoothEmbeddingConstant_nonneg) hM0
  have hK (k : ℕ) (t : Icc (0 : ℝ) T) (x : ℝ^3) :
      ‖fderiv ℝ ((V k).velocity t).field x‖ ≤ K := (V k).gradient_le_h3 M (hM k) t x
  apply Metric.cauchySeq_iff.mpr
  intro ε hε
  obtain ⟨N, hN⟩ :=
      Metric.cauchySeq_iff.mp hinit (ε / Real.exp (K * T)) (div_pos hε (Real.exp_pos _))
  refine ⟨N, fun j hj k hk ↦ ?_⟩
  have hb := (V k).velocityPath_norm_sub_le (V j) K hK0 (hK k)
  have hi := mul_lt_mul_of_pos_right (hN j hj k hk) (Real.exp_pos (K * T))
  rw [div_mul_cancel₀ _ (ne_of_gt (Real.exp_pos (K * T)))] at hi
  rw [dist_eq_norm, fieldPath_eq_velocityPath, fieldPath_eq_velocityPath]
  apply hb.trans_lt
  simpa only [dist_eq_norm, velocityPath_apply] using hi

/-- A common `H³` bound and uniform initial bounds of every order give uniform bounds of every
order on the whole interval. -/
theorem all_order_bounds_of_h3 (V : ℕ → Evolution T hT) (M : ℝ)
    (hM : ∀ k t, tensorNorm 3 ((V k).velocity t) ≤ M)
    (hinit : ∀ q, ∃ R : ℝ, ∀ k, tensorNorm q ((V k).velocity ⟨0, le_rfl, hT⟩) ≤ R) :
    ∀ q, ∃ C : ℝ, ∀ k t, tensorNorm q ((V k).velocity t) ≤ C := by
  intro q
  by_cases hq : 3 ≤ q
  · obtain ⟨R, hR⟩ := hinit q
    refine ⟨wordCount q *
        Real.sqrt (wordCount q * R ^ 2 * Real.exp (tameEnergyConstant q * M * T)), ?_⟩
    intro k t
    apply (tensorNorm_le_energy ((V k).velocity t) q).trans
    apply mul_le_mul_of_nonneg_left _ (wordCount_nonneg q)
    apply Real.sqrt_le_sqrt
    apply ((V k).higher_energy_of_h3 q hq M (hM k) t).trans
    apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
    exact (wordEnergy_le_tensorNorm _ q).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (tensorNorm_nonneg q _) (hR k) 2) (wordCount_nonneg q))
  · refine ⟨wordCount q * M, ?_⟩
    intro k t
    apply tensorNorm_le_wordCount
    intro n hn w
    exact (wordBound_tensorNorm 3 ((V k).velocity t) n (by omega) w).trans (hM k t)

end Evolution

variable {T : ℝ} {hT : 0 ≤ T}

/-- The limit evolution of a sequence with a common `H³` bound and Cauchy initial data. -/
@[expose] def limitEvolutionOfH3 (V : ℕ → Evolution T hT) (hpos : 0 < T) (M : ℝ)
    (hM : ∀ k t, tensorNorm 3 ((V k).velocity t) ≤ M)
    (hinit : ∀ q, ∃ R : ℝ, ∀ k, tensorNorm q ((V k).velocity ⟨0, le_rfl, hT⟩) ≤ R)
    (hcauchy : CauchySeq (fun k ↦ ((V k).velocity ⟨0, le_rfl, hT⟩).toLp)) : Evolution T hT :=
  limitEvolution V hpos (Evolution.all_order_bounds_of_h3 V M hM hinit)
    (Evolution.cauchyPath_of_initial V M hM hcauchy)

/-- The limit evolution starts at the `L²` limit of the initial velocities. -/
theorem limitEvolutionOfH3_initial (V : ℕ → Evolution T hT) (hpos : 0 < T) (M : ℝ)
    (hM : ∀ k t, tensorNorm 3 ((V k).velocity t) ≤ M)
    (hinit : ∀ q, ∃ R : ℝ, ∀ k, tensorNorm q ((V k).velocity ⟨0, le_rfl, hT⟩) ≤ R)
    (hcauchy : CauchySeq (fun k ↦ ((V k).velocity ⟨0, le_rfl, hT⟩).toLp)) (u0 : L2)
    (hu0 : Tendsto (fun k ↦ ((V k).velocity ⟨0, le_rfl, hT⟩).toLp) atTop (𝓝 u0)) :
    ((limitEvolutionOfH3 V hpos M hM hinit hcauchy).velocity ⟨0, le_rfl, hT⟩).toLp = u0 :=
  limitEvolution_initial V hpos (Evolution.all_order_bounds_of_h3 V M hM hinit)
    (Evolution.cauchyPath_of_initial V M hM hcauchy) u0 hu0

end EulerOrdinarySobolev
