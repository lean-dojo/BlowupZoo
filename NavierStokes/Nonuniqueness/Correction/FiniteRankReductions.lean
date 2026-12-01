/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Correction.Certificates
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.Interaction
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.OperatorNodes
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.GradientMesh
public import PDE.Analysis.Normed.YoungSplit

/-!
# The residual Gram field of the profile certificates from finite computations

The field `even_residual_gram` of `ProfileCertificates F` is reduced to finite statements about the
tables of the fields. The Gram form is bounded by its trace, `∫ ‖∑ cⱼ r̃ⱼ‖² ≤ (∑ cⱼ²) ∑ⱼ ∫ ‖r̃ⱼ‖²`
(`integral_norm_sq_sum_smul_le`). For any square-integrable field `Pⱼ` the residual `r̃ⱼ = aⱼ - qⱼ`
of `aⱼ = L_Ū φⱼ + ∇πⱼ` against `qⱼ = Q ψ̄ⱼ` splits as `(aⱼ - Pⱼ) - (qⱼ - Pⱼ)`, so
`∫ ‖r̃ⱼ‖² ≤ (1 + t) ∫ ‖aⱼ - Pⱼ‖² + (1 + 1/t) ∫ ‖qⱼ - Pⱼ‖²` for every `t > 0`
(`integral_norm_sq_sub_le_young`). With `Pⱼ` close to both fields the two energies are of the size
of the residual, so neither needs the precision of the cancellation
`∫ ‖aⱼ‖² - 2 ∫ ⟪aⱼ, qⱼ⟫ + ∫ ‖qⱼ‖²`. The first is a node sum
(`DecayingCoefficients.integral_sq_fieldOperator_sub_eq_nodes`); since `qⱼ = 0` outside `B(0, 32)`
the second is the ball integral of `‖qⱼ - Pⱼ‖²` plus the energy of `Pⱼ` outside the ball
(`integral_norm_sq_sub_eq_ball_add`). Bounds of the two energies give the field
(`even_residual_gram_of_split`).

Every statement is generic in the family of fields; the normalization of the stored arrays enters
only through the fields `F`.
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness

open MeasureTheory Metric NavierStokes.SpectralProfile NavierStokes.Nonuniqueness.FiniteRank
open PDE PDE.Analysis
open scoped RealInnerProductSpace BigOperators ENNReal

/-! ### Trace bound of a Gram form -/

/-- `∫ ‖∑ⱼ cⱼ rⱼ‖² ≤ (∑ⱼ cⱼ²) ∑ⱼ ∫ ‖rⱼ‖²` for square-integrable fields. -/
theorem integral_norm_sq_sum_smul_le {n : ℕ} (r : Fin n → ℝ^3 → ℝ^3)
    (hr : ∀ j, MemLp (r j) 2 volume) (c : Fin n → ℝ) :
    ∫ x, ‖∑ j, c j • r j x‖ ^ 2 ≤ (∑ j, c j ^ 2) * ∑ j, ∫ x, ‖r j x‖ ^ 2 := by
  have hint : ∀ j, Integrable (fun x ↦ ‖r j x‖ ^ 2) volume := fun j ↦
    (memLp_two_iff_integrable_sq_norm (hr j).aestronglyMeasurable).mp (hr j)
  have hpt : ∀ x, ‖∑ j, c j • r j x‖ ^ 2 ≤ (∑ j, c j ^ 2) * ∑ j, ‖r j x‖ ^ 2 := by
    intro x
    calc ‖∑ j, c j • r j x‖ ^ 2 ≤ (∑ j, |c j| * ‖r j x‖) ^ 2 := by
          gcongr
          refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun j _ ↦ ?_))
          rw [norm_smul, Real.norm_eq_abs]
      _ ≤ (∑ j, |c j| ^ 2) * ∑ j, ‖r j x‖ ^ 2 := Finset.sum_mul_sq_le_sq_mul_sq _ _ _
      _ = (∑ j, c j ^ 2) * ∑ j, ‖r j x‖ ^ 2 := by simp only [sq_abs]
  have hsum : Integrable (fun x ↦ (∑ j, c j ^ 2) * ∑ j, ‖r j x‖ ^ 2) volume :=
    (integrable_finsetSum _ fun j _ ↦ hint j).const_mul _
  have hmeas : AEStronglyMeasurable (fun x ↦ ‖∑ j, c j • r j x‖ ^ 2) volume :=
    ((Finset.aestronglyMeasurable_fun_sum _ fun j _ ↦
      ((hr j).aestronglyMeasurable.const_smul (c j))).norm.pow 2)
  calc ∫ x, ‖∑ j, c j • r j x‖ ^ 2 ≤ ∫ x, (∑ j, c j ^ 2) * ∑ j, ‖r j x‖ ^ 2 :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _) hsum
          (Filter.Eventually.of_forall hpt)
    _ = (∑ j, c j ^ 2) * ∑ j, ∫ x, ‖r j x‖ ^ 2 := by
        rw [integral_const_mul, integral_finsetSum _ fun j _ ↦ hint j]

/-- **The energy of a difference through an intermediate field.** -/
theorem integral_norm_sq_sub_le_young {a q P : ℝ^3 → ℝ^3} (ha : MemLp a 2 volume)
    (hq : MemLp q 2 volume) (hP : MemLp P 2 volume) {t : ℝ} (ht : 0 < t) :
    ∫ x, ‖a x - q x‖ ^ 2 ≤
      (1 + t) * (∫ x, ‖a x - P x‖ ^ 2) + (1 + 1 / t) * ∫ x, ‖q x - P x‖ ^ 2 := by
  have i1 : Integrable (fun x ↦ ‖a x - P x‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm (ha.sub hP).aestronglyMeasurable).mp (ha.sub hP)
  have i2 : Integrable (fun x ↦ ‖q x - P x‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm (hq.sub hP).aestronglyMeasurable).mp (hq.sub hP)
  have hsplit : ∫ x, ((1 + t) * ‖a x - P x‖ ^ 2 + (1 + 1 / t) * ‖q x - P x‖ ^ 2) =
      (1 + t) * (∫ x, ‖a x - P x‖ ^ 2) + (1 + 1 / t) * ∫ x, ‖q x - P x‖ ^ 2 := by
    rw [integral_add (i1.const_mul _) (i2.const_mul _), integral_const_mul, integral_const_mul]
  rw [← hsplit]
  refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
    ((i1.const_mul _).add (i2.const_mul _)) (Filter.Eventually.of_forall fun x ↦ ?_)
  have e : a x - q x = (a x - P x) - (q x - P x) := by abel
  change ‖a x - q x‖ ^ 2 ≤ (1 + t) * ‖a x - P x‖ ^ 2 + (1 + 1 / t) * ‖q x - P x‖ ^ 2
  rw [e]
  exact norm_sub_sq_le_young _ _ ht

/-- The energy of `q - P` for `q = 0` outside `B(0, R)`: the ball integral of `‖q - P‖²` plus the
energy of `P` outside the ball. -/
theorem integral_norm_sq_sub_eq_ball_add {q P : ℝ^3 → ℝ^3} (hq : MemLp q 2 volume)
    (hP : MemLp P 2 volume) {R : ℝ} (hqR : ∀ x : ℝ^3, R ≤ ‖x‖ → q x = 0) :
    ∫ x, ‖q x - P x‖ ^ 2 =
      (∫ x in ball (0 : ℝ^3) R, ‖q x - P x‖ ^ 2) + ∫ x in (ball (0 : ℝ^3) R)ᶜ, ‖P x‖ ^ 2 := by
  have i : Integrable (fun x ↦ ‖q x - P x‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm (hq.sub hP).aestronglyMeasurable).mp (hq.sub hP)
  rw [← integral_add_compl measurableSet_ball i]
  congr 1
  refine setIntegral_congr_fun measurableSet_ball.compl fun x hx ↦ ?_
  have hx' : R ≤ ‖x‖ := by
    simpa only [Set.mem_compl_iff, mem_ball, dist_zero_right, not_lt] using hx
  simp only [hqR x hx', zero_sub, norm_neg]

/-! ### The residual Gram form -/

variable {M L : ℕ}

/-- **The residual Gram field from an intermediate field.** For square-integrable fields `P j`,
bounds `T₁ j` of `∫ ‖L_Ū φⱼ + ∇πⱼ - P j‖²` and `T₂ j` of `∫ ‖Q ψ̄ⱼ - P j‖²`, weights `t j > 0`
and `∑ⱼ ((1 + tⱼ) T₁ⱼ + (1 + 1/tⱼ) T₂ⱼ) ≤ γ`, the residual Gram form is at most `γ ∑ cⱼ²`. -/
theorem even_residual_gram_of_split (F : Fin 19 → DecayingCoefficients M L)
    (hF : ∀ j, 0 < (F j).scale) (P : Fin 19 → ℝ^3 → ℝ^3) (hP : ∀ j, MemLp (P j) 2 volume)
    {T₁ T₂ t : Fin 19 → ℝ} (ht : ∀ j, 0 < t j)
    (h₁ : ∀ j, ∫ x, ‖DecayingCoefficients.fieldOperator frozenCandidate (F j) x - P j x‖ ^ 2 ≤
      T₁ j)
    (h₂ : ∀ j, ∫ x, ‖evenCompensatedEigenfunction j x - P j x‖ ^ 2 ≤ T₂ j) {γ : ℝ}
    (hsum : ∑ j, ((1 + t j) * T₁ j + (1 + 1 / t j) * T₂ j) ≤ γ) (c : Fin 19 → ℝ) :
    ∫ x, ‖∑ j, c j • evenFieldResidual F j x‖ ^ 2 ≤ γ * ∑ j, c j ^ 2 := by
  have hbase : 0 < frozenCandidate.scale := by rw [frozenCandidate_scale]; norm_num
  have henergy : ∀ j, ∫ x, ‖evenFieldResidual F j x‖ ^ 2 ≤
      (1 + t j) * T₁ j + (1 + 1 / t j) * T₂ j := by
    intro j
    have h := integral_norm_sq_sub_le_young
      ((F j).memLp_two_fieldOperator frozenCandidate (hF j) hbase)
      (memLp_evenCompensatedEigenfunction j 2) (hP j) (ht j)
    have e : (fun x ↦ ‖evenFieldResidual F j x‖ ^ 2) = fun x ↦
        ‖DecayingCoefficients.fieldOperator frozenCandidate (F j) x -
          evenCompensatedEigenfunction j x‖ ^ 2 := rfl
    rw [e]
    have h1 := mul_le_mul_of_nonneg_left (h₁ j) (by linarith [ht j] : (0 : ℝ) ≤ 1 + t j)
    have h2 := mul_le_mul_of_nonneg_left (h₂ j)
      (by have := ht j; positivity : (0 : ℝ) ≤ 1 + 1 / t j)
    exact h.trans (add_le_add h1 h2)
  calc ∫ x, ‖∑ j, c j • evenFieldResidual F j x‖ ^ 2 ≤
        (∑ j, c j ^ 2) * ∑ j, ∫ x, ‖evenFieldResidual F j x‖ ^ 2 :=
        integral_norm_sq_sum_smul_le _ (fun j ↦ memLp_two_evenFieldResidual F j (hF j)) c
    _ ≤ (∑ j, c j ^ 2) * γ := by
        refine mul_le_mul_of_nonneg_left ((Finset.sum_le_sum fun j _ ↦ henergy j).trans hsum)
          (Finset.sum_nonneg fun j _ ↦ sq_nonneg _)
    _ = γ * ∑ j, c j ^ 2 := mul_comm _ _

end NavierStokes.Nonuniqueness
