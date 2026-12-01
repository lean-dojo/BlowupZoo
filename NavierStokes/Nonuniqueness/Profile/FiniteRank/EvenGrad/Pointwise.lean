/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.GradNorms
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenSup.Pointwise

/-!
# The pointwise gradient form of the frozen even fields

Off the symmetry axis the combination `∑ⱼ (Zⱼₖ / 2^40) Dφⱼ(x)` of the derivatives of the frozen
even fields is `-(4π)^(-1/2)` times the derivative of the combined field `ψₖ`, whose entries in the
spherical frame are its gradient tables at `(arctan (|x| / 22), θ(x))`. A bound `m` of the sum of
the squared gradient tables of the combined fields therefore bounds the pairings with every
matrix by `m / (4π)` (`pointwise_grad_frozenEvenFields_le`).
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.FiniteRank.EvenGrad

open Finset Set PDE.CoordinateSystems PDE.CoordinateSystems.Spherical
  NavierStokes.Nonuniqueness.Ball
open NavierStokes.Nonuniqueness.FiniteRank NavierStokes.Nonuniqueness.FiniteRank.EvenMass
open NavierStokes.Nonuniqueness.FiniteRank.EvenSup PDE
open scoped RealInnerProductSpace

private theorem partialDeriv_eq_fderiv {f : ℝ^3 → ℝ^3} {x : ℝ^3} (hf : DifferentiableAt ℝ f x)
    (a b : Fin 3) :
    PDE.partialDeriv b (fun y ↦ f y a) x = fderiv ℝ f x (EuclideanSpace.single b 1) a := by
  rw [← partialDeriv_apply (u := f) (x := x) b a hf]
  rfl

/-- **The pointwise gradient form of the frozen even fields.** -/
theorem pointwise_grad_frozenEvenFields_le {m : ℝ}
    (hS : ∀ β ∈ Ioo 0 (Real.pi / 2), ∀ θ ∈ Ioo 0 Real.pi, ∑ k ∈ range 19, ∑ p : Fin 3,
      ∑ q : Fin 3, ((combinedEvenField k).gradientTrig p q).eval β θ ^ 2 ≤ m)
    {x : ℝ^3} (hx : x ∉ symmetryAxis) (U : Fin 3 → Fin 3 → ℝ) :
    ∑ k, (∑ j, (evenMapZ j k : ℝ) / 2 ^ 40 * ∑ a, ∑ b,
      PDE.partialDeriv b (fun y ↦ (frozenEvenFields j).cartesianVelocity y a) x * U a b) ^ 2 ≤
        (√(m / (4 * Real.pi))) ^ 2 * ∑ a, ∑ b, U a b ^ 2 := by
  have hx0 := ne_zero_of_notMem_symmetryAxis hx
  have hst : ∀ j, (storedEvenField j).scale = 22 := storedEvenField_scale
  have hd : ∀ j, DifferentiableAt ℝ (storedEvenField j).cartesianVelocity x := fun j ↦
    ((storedEvenField j).contDiffAt_cartesianVelocity hx0).differentiableAt (by simp)
  set ν := eigenvectorNormalization
  set β := Real.arctan (‖x‖ / 22)
  set θ := polarAngle x
  set φ := azimuthalAngle x
  have hβ : β ∈ Ioo 0 (Real.pi / 2) :=
    ⟨Real.arctan_pos.mpr (div_pos (norm_pos_iff.mpr hx0) (by norm_num)),
      Real.arctan_lt_pi_div_two _⟩
  have hθ : θ ∈ Ioo 0 Real.pi := polarAngle_mem_Ioo hx
  set D : Fin 19 → ℝ^3 →L[ℝ] ℝ^3 := fun k ↦ fderiv ℝ (combinedEvenField k).cartesianVelocity x
  have hD : ∀ k : Fin 19, fderiv ℝ (combinedEvenField k).cartesianVelocity x =
      ∑ j : Fin 19, ((supZ k (j : ℕ) : ℝ) / 2 ^ 40) •
        fderiv ℝ (storedEvenField j).cartesianVelocity x :=
    fun k ↦ DecayingCoefficients.fderiv_cartesianVelocity_combine storedEvenField _
      (by norm_num) hst hx
  have hcomb : ∀ k : Fin 19, ∑ j, (evenMapZ j k : ℝ) / 2 ^ 40 * ∑ a, ∑ b,
      PDE.partialDeriv b (fun y ↦ (frozenEvenFields j).cartesianVelocity y a) x * U a b =
        -ν * ∑ a, ∑ b, D k (EuclideanSpace.single b 1) a * U a b := by
    intro k
    have hf : ∀ j a b, PDE.partialDeriv b (fun y ↦ (frozenEvenFields j).cartesianVelocity y a) x
        = -ν * fderiv ℝ (storedEvenField j).cartesianVelocity x (EuclideanSpace.single b 1) a := by
      intro j a b
      rw [cartesianVelocity_frozenEvenFields, partialDeriv_eq_fderiv ((hd j).const_smul _),
        fderiv_const_smul (hd j)]
      rfl
    simp only [hf, D, hD k, _root_.sum_apply, smul_apply, WithLp.ofLp_sum, WithLp.ofLp_smul,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul, supZ_val, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine sum_congr rfl fun a _ ↦ ?_
    rw [Finset.sum_comm]
    exact sum_congr rfl fun b _ ↦ sum_congr rfl fun j _ ↦ by ring
  have hν : ν ^ 2 = (4 * Real.pi)⁻¹ := by
    simp only [ν]
    rw [eigenvectorNormalization, inv_pow, Real.sq_sqrt (by positivity)]
  have hcs : ∀ k : Fin 19, (∑ a, ∑ b, D k (EuclideanSpace.single b 1) a * U a b) ^ 2 ≤
      (∑ a, ∑ b, D k (EuclideanSpace.single b 1) a ^ 2) * ∑ a, ∑ b, U a b ^ 2 := by
    intro k
    simp only [← Fintype.sum_prod_type']
    exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  have hG : ∀ k : Fin 19, ∑ a, ∑ b, D k (EuclideanSpace.single b 1) a ^ 2 =
      ∑ p, ∑ q, ((combinedEvenField k).gradientTrig p q).eval β θ ^ 2 := by
    intro k
    rw [sum_sq_apply_single_eq_sum_sq_inner_frame (D k) θ φ]
    refine sum_congr rfl fun p _ ↦ sum_congr rfl fun q _ ↦ ?_
    rw [(combinedEvenField k).frame_fderiv_cartesianVelocity (by change (0 : ℝ) < 22; norm_num)
      hx0 p q]
    rfl
  have hU0 : 0 ≤ ∑ a, ∑ b, U a b ^ 2 := sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ sq_nonneg _
  have hm0 : 0 ≤ m := (sum_nonneg fun k _ ↦ sum_nonneg fun p _ ↦ sum_nonneg fun q _ ↦
    sq_nonneg _).trans (hS β hβ θ hθ)
  rw [Real.sq_sqrt (by positivity)]
  calc ∑ k, (∑ j, (evenMapZ j k : ℝ) / 2 ^ 40 * ∑ a, ∑ b,
        PDE.partialDeriv b (fun y ↦ (frozenEvenFields j).cartesianVelocity y a) x * U a b) ^ 2
      = (4 * Real.pi)⁻¹ * ∑ k : Fin 19,
          (∑ a, ∑ b, D k (EuclideanSpace.single b 1) a * U a b) ^ 2 := by
        rw [Finset.mul_sum]
        refine sum_congr rfl fun k _ ↦ ?_
        rw [hcomb k, mul_pow, neg_sq, hν]
    _ ≤ (4 * Real.pi)⁻¹ * ∑ k : Fin 19,
          (∑ p, ∑ q, ((combinedEvenField k).gradientTrig p q).eval β θ ^ 2) *
            ∑ a, ∑ b, U a b ^ 2 := by
        refine mul_le_mul_of_nonneg_left (sum_le_sum fun k _ ↦ ?_) (by positivity)
        rw [← hG k]
        exact hcs k
    _ = (4 * Real.pi)⁻¹ * ((∑ k ∈ range 19, ∑ p : Fin 3, ∑ q : Fin 3,
          ((combinedEvenField k).gradientTrig p q).eval β θ ^ 2) * ∑ a, ∑ b, U a b ^ 2) := by
        rw [← Finset.sum_mul, ← Fin.sum_univ_eq_sum_range (fun k ↦ ∑ p : Fin 3, ∑ q : Fin 3,
          ((combinedEvenField k).gradientTrig p q).eval β θ ^ 2) 19]
    _ ≤ (4 * Real.pi)⁻¹ * (m * ∑ a, ∑ b, U a b ^ 2) := by
        gcongr
        exact hS β hβ θ hθ
    _ = m / (4 * Real.pi) * ∑ a, ∑ b, U a b ^ 2 := by ring

end NavierStokes.Nonuniqueness.FiniteRank.EvenGrad
