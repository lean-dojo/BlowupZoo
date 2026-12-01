/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Determinant.Reduction

/-!
# The PSD split with the energies of the dual fields less the intermediate fields

For square-integrable intermediate fields `P j`, the residual Gram form is at most
`(1 + t) (A₀ + m εA 1) + (1 + 1/t) R_B` by `‖x - y‖² ≤ (1 + t) ‖x‖² + (1 + 1/t) ‖y‖²`, with `A₀`
from an entrywise enclosure of the Gram matrix of `S j - P j`. When only the energies
`∫ ‖g j - P j‖²` of the dual fields less the intermediate fields are known, Cauchy-Schwarz in the
coefficients gives `‖∑ v_j (g_j - P_j)‖² ≤ (∑_j ∫ ‖g_j - P_j‖²) ∑ v_j²`
(`norm_sum_smul_sq_le_trace`), so `R_B = β 1` with `β` a bound of the summed energies
(`residual_le_split_trace`).
-/

@[expose] public noncomputable section

open MeasureTheory Set Finset SobolevSpace SobolevSpace.GraphSpace
open PDE.Analysis.Operator
open scoped ENNReal Sobolev RealInnerProductSpace Matrix

namespace NavierStokes.Nonuniqueness.Determinant

open NavierStokes.Selfsimilar NavierStokes.Stationary PDE

variable {n m : ℕ} (T : DilationTestSpace n) {c : ℝ} (hc : 0 < c)

/-- **Cauchy-Schwarz in the coefficients**: `‖∑ v_j y_j‖² ≤ (∑ ‖y_j‖²) ∑ v_j²`. -/
theorem norm_sum_smul_sq_le_trace {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    (y : Fin m → X) (v : Fin m → ℝ) :
    ‖∑ j, v j • y j‖ ^ 2 ≤ (∑ j, ‖y j‖ ^ 2) * ∑ j, v j ^ 2 := by
  have h1 : ‖∑ j, v j • y j‖ ≤ ∑ j, |v j| * ‖y j‖ :=
    (norm_sum_le _ _).trans (le_of_eq (sum_congr rfl fun j _ ↦ by
      rw [norm_smul, Real.norm_eq_abs]))
  have h2 := sum_mul_sq_le_sq_mul_sq univ (fun j ↦ |v j|) (fun j ↦ ‖y j‖)
  calc ‖∑ j, v j • y j‖ ^ 2 ≤ (∑ j, |v j| * ‖y j‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ ≤ (∑ j, |v j| ^ 2) * ∑ j, ‖y j‖ ^ 2 := h2
    _ = _ := by simp only [sq_abs]; ring

/-- For a square-integrable vector field, the squared norm of its mass-space representative is its
L² energy, converting trace bounds into sums of integral errors. -/
theorem norm_massField_sq {f : ℝ^n → ℝ^n} (hf : MemLp f 2 volume) :
    ‖massField f hf‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_massField_massField]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ real_inner_self_eq_norm_sq _)

/-- **Residual bound through an intermediate field, with the energies of `g j - P j`.** The
residual Gram bound is `(1 + t) (A₀ + m εA 1) + ((1 + 1/t) β) 1`, from an enclosure of the Gram
matrix of `S j - P j` and a bound `β` of `∑_j ∫ ‖g j - P j‖²`. -/
theorem residual_le_split_trace (D : Submodule ℝ (T.weighted c))
    (L : D →ₗ[ℝ] StrongDual ℝ (T.weighted c)) (g S P : Fin m → ℝ^n → ℝ^n)
    (hg : ∀ i, MemLp (g i) 2 volume) (hS : ∀ i, MemLp (S i) 2 volume)
    (hP : ∀ i, MemLp (P i) 2 volume)
    (φ : Fin m → T.weighted c) (hφ : ∀ j, φ j ∈ D)
    (hstrong : ∀ j x, L ⟨φ j, hφ j⟩ x = ⟪massField (S j) (hS j), T.weightedMass hc x⟫)
    {A₀ Q₀ : Matrix (Fin m) (Fin m) ℝ} {εA εQ β t gR δ : ℝ} (ht : 0 < t)
    (hAsymm : A₀.IsSymm)
    (hA : ∀ a b, |(∫ x, ⟪S a x - P a x, S b x - P b x⟫) - A₀ a b| ≤ εA)
    (hB : ∑ j, ∫ x, ‖g j x - P j x‖ ^ 2 ≤ β)
    (hQ : ∀ a b, |(∫ x, ⟪g a x, g b x⟫) - Q₀ a b| ≤ εQ) (hgR : 0 ≤ gR)
    (hcert : ∀ v : Fin m → ℝ, 0 ≤ ∑ i, ∑ j,
      (gR * ((1 + t) • (A₀ + ((m : ℝ) * εA) • 1) + ((1 + 1 / t) * β) • 1) i j -
        c⁻¹ * (((1 + t) • (A₀ + ((m : ℝ) * εA) • 1) + ((1 + 1 / t) * β) • 1) *
          (Q₀ + ((m : ℝ) * εQ) • 1) *
          ((1 + t) • (A₀ + ((m : ℝ) * εA) • 1) + ((1 + 1 / t) * β) • 1)) i j) *
        v i * v j)
    (hδ : √(gR * c⁻¹) ≤ δ) (h : T.weighted c) :
    ‖L ⟨reconstruction φ (coordinateMap (coordinate T hc g hg) h), reconstruction_mem hφ _⟩ -
        coordTranspose (coordinateMap (coordinate T hc g hg))
          (coordinateMap (coordinate T hc g hg) h)‖ ≤ δ * ‖h‖ := by
  have hSP : ∀ i, MemLp (S i - P i) 2 volume := fun i ↦ (hS i).sub (hP i)
  have hgP : ∀ i, MemLp (g i - P i) 2 volume := fun i ↦ (hg i).sub (hP i)
  have hsym : (((1 + t) • (A₀ + ((m : ℝ) * εA) • 1) + ((1 + 1 / t) * β) • 1 :
      Matrix (Fin m) (Fin m) ℝ)).IsSymm :=
    ((hAsymm.add (Matrix.isSymm_one.smul _)).smul _).add (Matrix.isSymm_one.smul _)
  refine residual_le_of_bound T hc D L g S hg hS φ hφ hstrong ?_ hsym ?_ hgR hcert hδ h
  · refine norm_sum_smul_sq_le_of_inner _ fun a b ↦ ?_
    rw [inner_massField_massField]
    exact hQ a b
  · intro v
    have hr : ∑ j, v j • residualRepresenter g S hg hS j =
        ∑ j, v j • massField (S j - P j) (hSP j) - ∑ j, v j • massField (g j - P j) (hgP j) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [residualRepresenter, massField_sub (hS j) (hP j), massField_sub (hg j) (hP j),
        ← smul_sub]
      congr 1
      abel
    have h1 := norm_sum_smul_sq_le_of_inner (fun j ↦ massField (S j - P j) (hSP j))
      (fun a b ↦ by rw [inner_massField_massField]; exact hA a b) v
    have h2 := norm_sum_smul_sq_le_trace (fun j ↦ massField (g j - P j) (hgP j)) v
    have htr : ∑ j, ‖massField (g j - P j) (hgP j)‖ ^ 2 ≤ β := by
      refine le_of_eq_of_le (sum_congr rfl fun j _ ↦ ?_) hB
      rw [norm_massField_sq]
      rfl
    have hv : 0 ≤ ∑ j, v j ^ 2 := sum_nonneg fun j _ ↦ sq_nonneg _
    have hone : ∑ i, ∑ j, (1 : Matrix (Fin m) (Fin m) ℝ) i j * v i * v j = ∑ j, v j ^ 2 := by
      refine sum_congr rfl fun i _ ↦ ?_
      simp [Matrix.one_apply, sq]
    rw [hr]
    refine (norm_sub_sq_le_young _ _ ht).trans ?_
    have ht1 : 0 ≤ 1 + t := by linarith
    have ht2 : 0 ≤ 1 + 1 / t := by positivity
    calc (1 + t) * ‖∑ j, v j • massField (S j - P j) (hSP j)‖ ^ 2 +
          (1 + 1 / t) * ‖∑ j, v j • massField (g j - P j) (hgP j)‖ ^ 2
        ≤ (1 + t) * ∑ i, ∑ j, (A₀ + ((m : ℝ) * εA) • 1) i j * v i * v j +
          (1 + 1 / t) * (β * ∑ j, v j ^ 2) := by
          gcongr
          exact h2.trans (mul_le_mul_of_nonneg_right htr hv)
      _ = _ := by
          rw [← hone]
          simp only [Finset.mul_sum, ← Finset.sum_add_distrib, Matrix.add_apply,
            Matrix.smul_apply, smul_eq_mul]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          ring

end NavierStokes.Nonuniqueness.Determinant
