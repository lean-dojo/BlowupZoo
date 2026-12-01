/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.Eigenvalue.EigenvalueBracket
public import NavierStokes.Nonuniqueness.Eigenvalue.ResidualTrace
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.RemainderEnergy

/-!
# The residual of a shifted family through its tables

For a shifted family `𝒟` with tables `Q` at the shift `μ`, the frozen fields `F_j = c B_j`,
`c = -(4π)^(-1/2)`, and the weights `σ_j = 4 κ_j` (`shiftedWeight`, the stored fields are a
quarter of the solved ones), the residual hypothesis of
`Eigenvalue.exists_unstable_eigen_mem_Ioo_of_fields` follows from the PSD split
`Determinant.residual_le_split_trace` with the intermediate fields
`X_j = σ_j c (T_{Q_j} + μ B_j)` (`shiftedIntermediate`):

* the strong residuals less `X_j` are `σ_j c` times the residuals `R⁰(B_j) - T_{Q_j}` of the
  stored fields at the spectral parameter `0` less their tables (`tableResidual`,
  `shiftedResidual_sub_intermediate`), so an enclosure of their Gram matrix in the shape of
  `residualGram_enclosure` encloses the Gram matrix of the split
  (`abs_integral_inner_shiftedResidual_sub_le`);
* the dual fields less `X_j` are the dual fields less the intermediate fields of the route at
  `μ = 0` less `σ_j c` times the remainder fields `T_Q - T_P / 4 + μ B`
  (`oddDualField_sub_shiftedIntermediate`), so by Young's inequality their summed energies are at
  most `(1 + ε) β₀ + (1 + 1/ε) (4/π) 26 R` with `β₀` the bound of `res_hB` and `R` a bound of the
  energies of the remainder fields (`sum_integral_norm_oddDualField_sub_le`);
* **`shiftedResidual_pairing_le`**: with the dual Gram enclosure, the sandwich certificate and
  `√(g / ω) ≤ δ`, `ω = Frozen.energyWeight`, the residual pairing of the shifted strong residuals
  holds with `p = -1`.
-/

@[expose] public noncomputable section

open MeasureTheory SobolevSpace SobolevSpace.GraphSpace PDE.Analysis.Operator
open NavierStokes.SpectralProfile NavierStokes.Nonuniqueness.FiniteRank
open scoped Sobolev RealInnerProductSpace Matrix

namespace NavierStokes.Nonuniqueness.Shifted

open NavierStokes.Selfsimilar NavierStokes.Nonuniqueness.Eigenvalue PDE CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (oddTableField storedP)

set_option linter.missingDocs true

variable (𝒟 : TableFamily) (Q : ℕ → ℕ → ℕ) (μ : ℝ)

/-- The weights `4 κ_j` of the determinant fields of a shifted family. -/
def shiftedWeight (j : Fin 25) : ℝ := 4 * oddDualWeight j

/-- The residual of the stored field `a` at the spectral parameter `0` less its table `Q`. -/
def tableResidual (a : ℕ) : ℝ^3 → ℝ^3 :=
  (𝒟.fieldN a).linearizedPressureResidual refinedCandidate 0 (-1) -
    oddTableField (𝒟.fieldN a).scale (fun k ↦ qTable Q a k)

/-- The intermediate fields `X_j = σ_j c (T_{Q_j} + μ B_j)` of the split. -/
def shiftedIntermediate (j : Fin 25) : ℝ^3 → ℝ^3 :=
  (shiftedWeight j * -Ball.eigenvectorNormalization) •
    (oddTableField 22 (qTable Q j) + μ • (𝒟.fieldN j).cartesianVelocity)

/-- The intermediate fields are square integrable. -/
theorem memLp_shiftedIntermediate (j : Fin 25) : MemLp (shiftedIntermediate 𝒟 Q μ j) 2 volume :=
  ((Determinant.memLp_two_oddTableField (by norm_num) (oddVelocityParity_qTable Q j)).add
    (((𝒟.fieldN j).memLp_two_cartesianVelocity
      (lt_of_lt_of_eq (by norm_num) (𝒟.field_scale _).symm)).const_smul μ)).const_smul _

/-- **The strong residuals less the intermediate fields** are `σ_j c` times the residuals of the
stored fields less their tables. -/
theorem shiftedResidual_sub_intermediate (j : Fin 25) (x : ℝ^3) :
    shiftedResidual 𝒟.frozenField (shiftedWeight) μ (-1) j x - shiftedIntermediate 𝒟 Q μ j x =
      (shiftedWeight j * -Ball.eigenvectorNormalization) • tableResidual 𝒟 Q j x := by
  rw [shiftedResidual_eq]
  simp only [determinantResidual, Determinant.strongResidual, shiftedIntermediate, tableResidual,
    TableFamily.linearizedPressureResidual_frozenField, TableFamily.cartesianVelocity_frozenField,
    frozenCandidate_eq, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, 𝒟.fieldN_eq j.isLt, Fin.eta,
    TableFamily.field_scale]
  module

/-- The Gram matrix of the strong residuals less the intermediate fields: `σ_a σ_b c²` times
the Gram matrix of the residuals of the stored fields less their tables. -/
theorem integral_inner_shiftedResidual_sub (a b : Fin 25) :
    ∫ x, ⟪shiftedResidual 𝒟.frozenField (shiftedWeight) μ (-1) a x -
        shiftedIntermediate 𝒟 Q μ a x, shiftedResidual 𝒟.frozenField (shiftedWeight) μ (-1) b x -
        shiftedIntermediate 𝒟 Q μ b x⟫ =
      shiftedWeight a * shiftedWeight b * Ball.eigenvectorNormalization ^ 2 *
        ∫ x, ⟪tableResidual 𝒟 Q a x, tableResidual 𝒟 Q b x⟫ := by
  rw [← integral_const_mul]
  congr 1
  funext x
  rw [shiftedResidual_sub_intermediate, shiftedResidual_sub_intermediate, real_inner_smul_left,
    real_inner_smul_right]
  ring

/-- **The Gram enclosure of the split** from an enclosure `C ± E` of the Gram matrix of the
residuals of the stored fields less their tables on `a ≤ b`. -/
theorem abs_integral_inner_shiftedResidual_sub_le {C E : ℕ → ℕ → ℝ}
    (hR : ∀ a b : ℕ, a ≤ b → b < 25 →
      |(∫ x, ⟪tableResidual 𝒟 Q a x, tableResidual 𝒟 Q b x⟫) - C a b| ≤ E a b)
    (a b : Fin 25) :
    |(∫ x, ⟪shiftedResidual 𝒟.frozenField (shiftedWeight) μ (-1) a x -
        shiftedIntermediate 𝒟 Q μ a x, shiftedResidual 𝒟.frozenField (shiftedWeight) μ (-1) b x -
        shiftedIntermediate 𝒟 Q μ b x⟫) -
      shiftedWeight a * shiftedWeight b * Ball.eigenvectorNormalization ^ 2 *
        C (min a b) (max a b)| ≤
      |shiftedWeight a * shiftedWeight b| * Ball.eigenvectorNormalization ^ 2 *
        E (min a b) (max a b) := by
  rw [integral_inner_shiftedResidual_sub, ← mul_sub, abs_mul, abs_mul,
    abs_of_nonneg (sq_nonneg Ball.eigenvectorNormalization)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rcases le_total (a : ℕ) b with hab | hab
  · rw [min_eq_left hab, max_eq_right hab]
    exact hR a b hab b.isLt
  · rw [min_eq_right hab, max_eq_left hab]
    have e : (∫ x, ⟪tableResidual 𝒟 Q a x, tableResidual 𝒟 Q b x⟫) =
        ∫ x, ⟪tableResidual 𝒟 Q b x, tableResidual 𝒟 Q a x⟫ :=
      integral_congr_ae (Filter.Eventually.of_forall fun x ↦ real_inner_comm _ _)
    rw [e]
    exact hR b a hab a.isLt

/-- The dual fields less the intermediate fields: the dual fields less the intermediate fields
of the route at `μ = 0`, less `σ_j c` times the remainder fields. -/
theorem oddDualField_sub_shiftedIntermediate (j : Fin 25) :
    oddDualField j - shiftedIntermediate 𝒟 Q μ j =
      (oddDualField j - oddIntermediate oddDualWeight j) -
        (shiftedWeight j * -Ball.eigenvectorNormalization) • remainderField 𝒟 Q μ j := by
  funext x
  simp only [Pi.sub_apply, Pi.smul_apply, Pi.add_apply, shiftedIntermediate, remainderField,
    oddIntermediate, oddFrozenTable_eq, shiftedWeight]
  module

/-- The energy of a dual field less its intermediate field, by Young's inequality. -/
theorem integral_norm_oddDualField_sub_le {ε : ℝ} (hε : 0 < ε) (j : Fin 25) :
    ∫ x, ‖oddDualField j x - shiftedIntermediate 𝒟 Q μ j x‖ ^ 2 ≤
      (1 + ε) * (∫ x, ‖oddDualField j x - oddIntermediate oddDualWeight j x‖ ^ 2) +
        (1 + 1 / ε) * ((shiftedWeight j * -Ball.eigenvectorNormalization) ^ 2 *
          ∫ x, ‖remainderField 𝒟 Q μ j x‖ ^ 2) := by
  set s := shiftedWeight j * -Ball.eigenvectorNormalization
  have hg := memLp_oddDualField j
  have hI := memLp_oddIntermediate oddDualWeight j
  have hX := memLp_shiftedIntermediate 𝒟 Q μ j
  have hr := memLp_remainderField (𝒟 := 𝒟) Q μ j
  have h₁ : ∫ x, ‖oddDualField j x - shiftedIntermediate 𝒟 Q μ j x‖ ^ 2 =
      ‖massField (oddDualField j - oddIntermediate oddDualWeight j) (hg.sub hI) -
        s • massField (remainderField 𝒟 Q μ j) hr‖ ^ 2 := by
    rw [← massField_smul, ← Determinant.massField_sub, Determinant.norm_massField_sq]
    congr 1
    funext x
    rw [← oddDualField_sub_shiftedIntermediate]
    rfl
  rw [h₁]
  refine (norm_sub_sq_le_young _ _ hε).trans (le_of_eq ?_)
  rw [Determinant.norm_massField_sq, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
    Determinant.norm_massField_sq]
  rfl

/-- **The summed energies of the dual fields less the intermediate fields**, from the ball
energies of the route at `μ = 0` and a bound `R` of the energies of the remainder fields. -/
theorem sum_integral_norm_oddDualField_sub_le {ε R : ℝ} (hε : 0 < ε) {T₂ : Fin 25 → ℝ}
    (h₂ : ∀ a, ∫ x in Metric.ball (0 : ℝ^3) 32,
      ‖Determinant.compensatedOddEigenfunction publishedCompensation a x -
          oddFrozenTable a x‖ ^ 2 ≤ T₂ a)
    (hT₂ : ∑ a, (ampKHi a a : ℝ) * T₂ a ≤ 39 / 10 ^ 7)
    (hrem : ∀ a : Fin 25, ∫ x, ‖remainderField 𝒟 Q μ a x‖ ^ 2 ≤ R) :
    ∑ j, ∫ x, ‖oddDualField j x - shiftedIntermediate 𝒟 Q μ j x‖ ^ 2 ≤
      (1 + ε) * ((resBetaNum : ℝ) / 2 ^ 60) + (1 + 1 / ε) * (4 / Real.pi * 26 * R) := by
  have hR : 0 ≤ R := (integral_nonneg fun _ ↦ sq_nonneg _).trans (hrem 0)
  have hK : ∑ a : Fin 25, ((ampKHi a a : ℚ) : ℝ) ≤ 26 := by
    have h := (Rat.cast_le (K := ℝ)).mpr (of_decide_eq_true resKSumOk_eq)
    push_cast at h
    exact h
  have hterm : ∀ j, (shiftedWeight j * -Ball.eigenvectorNormalization) ^ 2 *
      ∫ x, ‖remainderField 𝒟 Q μ j x‖ ^ 2 ≤ 4 / Real.pi * ((ampKHi j j : ℚ) : ℝ) * R := by
    intro j
    have hk : oddDualWeight j ^ 2 ≤ ((ampKHi j j : ℚ) : ℝ) := by
      rw [sq]
      exact (le_abs_self _).trans (oddDualWeight_mul_le j j)
    have e : (shiftedWeight j * -Ball.eigenvectorNormalization) ^ 2 =
        4 / Real.pi * oddDualWeight j ^ 2 := by
      rw [mul_pow, neg_sq, Ball.eigenvectorNormalization_sq, shiftedWeight]
      field_simp
    rw [e, mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul hk (hrem j)
      (integral_nonneg fun _ ↦ sq_nonneg _) (le_trans (sq_nonneg _) hk))
      (by positivity : (0 : ℝ) ≤ 4 / Real.pi)
  calc ∑ j, ∫ x, ‖oddDualField j x - shiftedIntermediate 𝒟 Q μ j x‖ ^ 2
      ≤ ∑ j, ((1 + ε) * (∫ x, ‖oddDualField j x - oddIntermediate oddDualWeight j x‖ ^ 2) +
          (1 + 1 / ε) * (4 / Real.pi * ((ampKHi j j : ℚ) : ℝ) * R)) :=
        Finset.sum_le_sum fun j _ ↦ (integral_norm_oddDualField_sub_le 𝒟 Q μ hε j).trans
          (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hterm j)
            (by positivity : (0 : ℝ) ≤ 1 + 1 / ε)))
    _ = (1 + ε) * (∑ j, ∫ x, ‖oddDualField j x - oddIntermediate oddDualWeight j x‖ ^ 2) +
          (1 + 1 / ε) * (4 / Real.pi * (∑ j : Fin 25, ((ampKHi j j : ℚ) : ℝ)) * R) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.sum_mul,
          ← Finset.mul_sum]
    _ ≤ (1 + ε) * ((resBetaNum : ℝ) / 2 ^ 60) + (1 + 1 / ε) * (4 / Real.pi * 26 * R) := by
        gcongr
        exact res_hB h₂ hT₂

set_option maxRecDepth 2000 in
/-- **The residual of a shifted family through its tables.** From an enclosure `C ± E` of the Gram
matrix of the residuals of the stored fields less their tables (in the shape of
`residualGram_enclosure`), midpoints `A₀` (dyadic in the certificate) of the scaled enclosure within
`εA`, the ball energies of the route at `μ = 0`, a bound `R` of the energies of
the remainder fields, the dual Gram enclosure, the sandwich certificate of the split matrix and
`√(g / ω) ≤ δ` (`ω = Frozen.energyWeight`), the shifted strong residuals of the frozen fields with
the weights `4 κ_j` satisfy the residual hypothesis of `exists_unstable_eigen_mem_Ioo_of_fields`,
with `p = -1`. -/
theorem shiftedResidual_pairing_le {C E : ℕ → ℕ → ℝ}
    (hR : ∀ a b : ℕ, a ≤ b → b < 25 →
      |(∫ x, ⟪tableResidual 𝒟 Q a x, tableResidual 𝒟 Q b x⟫) - C a b| ≤ E a b)
    {A₀ Q₀ : Matrix (Fin 25) (Fin 25) ℝ} {εA εQ β t gR δ ε R : ℝ} (ht : 0 < t) (hε : 0 < ε)
    (hAsymm : A₀.IsSymm)
    (hA₀ : ∀ a b : Fin 25, |shiftedWeight a * shiftedWeight b * Ball.eigenvectorNormalization ^ 2 *
        C (min a b) (max a b) - A₀ a b| + |shiftedWeight a * shiftedWeight b| *
        Ball.eigenvectorNormalization ^ 2 * E (min a b) (max a b) ≤ εA)
    {T₂ : Fin 25 → ℝ}
    (h₂ : ∀ a, ∫ x in Metric.ball (0 : ℝ^3) 32,
      ‖Determinant.compensatedOddEigenfunction publishedCompensation a x -
          oddFrozenTable a x‖ ^ 2 ≤ T₂ a)
    (hT₂ : ∑ a, (ampKHi a a : ℝ) * T₂ a ≤ 39 / 10 ^ 7)
    (hrem : ∀ a : Fin 25, ∫ x, ‖remainderField 𝒟 Q μ a x‖ ^ 2 ≤ R)
    (hβ : (1 + ε) * ((resBetaNum : ℝ) / 2 ^ 60) + (1 + 1 / ε) * (4 / Real.pi * 26 * R) ≤ β)
    (hQ : ∀ a b, |(∫ x, ⟪oddDualField a x, oddDualField b x⟫) - Q₀ a b| ≤ εQ) (hgR : 0 ≤ gR)
    (hcert : ∀ v : Fin 25 → ℝ, 0 ≤ ∑ i, ∑ j,
      (gR * ((1 + t) • (A₀ + (((25 : ℕ) : ℝ) * εA) • 1) + ((1 + 1 / t) * β) • 1) i j -
        (Frozen.energyWeight : ℝ)⁻¹ *
          (((1 + t) • (A₀ + (((25 : ℕ) : ℝ) * εA) • 1) + ((1 + 1 / t) * β) • 1) *
            (Q₀ + (((25 : ℕ) : ℝ) * εQ) • 1) *
            ((1 + t) • (A₀ + (((25 : ℕ) : ℝ) * εA) • 1) + ((1 + 1 / t) * β) • 1)) i j) *
        v i * v j)
    (hδ : √(gR * (Frozen.energyWeight : ℝ)⁻¹) ≤ δ) :
    ∃ p : ℝ, ∀ h x : oddTests.weighted Frozen.energyWeight,
      |⟪∑ j, oddCoordinates oddTests energyWeight_pos h j •
          (massField (shiftedResidual 𝒟.frozenField shiftedWeight μ p j)
            (memLp_shiftedResidual 𝒟.frozenField 𝒟.frozenField_scale_eq shiftedWeight μ p j) -
            massField (oddDualField j) (memLp_oddDualField j)),
        oddTests.weightedMass energyWeight_pos x⟫| ≤ δ * ‖h‖ * ‖x‖ := by
  refine ⟨-1, fun h x ↦ ?_⟩
  set D := oddTests.weightedGraphDomain energyWeight_pos
  set Lop : D →ₗ[ℝ] StrongDual ℝ (oddTests.weighted Frozen.energyWeight) :=
    oddTests.weightedLinearization energyWeight_pos frozenLinfty +
      (μ • oddTests.weightedL2Form energyWeight_pos).toLinearMap ∘ₗ D.subtype with hLop
  have hS := memLp_shiftedResidual 𝒟.frozenField 𝒟.frozenField_scale_eq shiftedWeight μ (-1)
  have hφ := determinantField_mem 𝒟.frozenField 𝒟.frozenField_scale_eq shiftedWeight
  have hstrong : ∀ j x, Lop ⟨determinantField 𝒟.frozenField 𝒟.frozenField_scale_eq
      shiftedWeight j, hφ j⟩ x = ⟪massField (shiftedResidual 𝒟.frozenField shiftedWeight μ (-1) j)
        (hS j), oddTests.weightedMass energyWeight_pos x⟫ := fun j x ↦ by
    rw [← weightedLinearization_add_determinantField 𝒟.frozenField 𝒟.frozenField_scale_eq
      shiftedWeight μ (-1) j x, hLop]
    simp
  have hAε : ∀ a b : Fin 25,
      |(∫ x, ⟪shiftedResidual 𝒟.frozenField shiftedWeight μ (-1) a x -
          shiftedIntermediate 𝒟 Q μ a x, shiftedResidual 𝒟.frozenField shiftedWeight μ (-1) b x -
          shiftedIntermediate 𝒟 Q μ b x⟫) - A₀ a b| ≤ εA := fun a b ↦ by
    have h₁ := abs_integral_inner_shiftedResidual_sub_le 𝒟 Q μ hR a b
    refine (abs_sub_le _ (shiftedWeight a * shiftedWeight b * Ball.eigenvectorNormalization ^ 2 *
      C (min a b) (max a b)) _).trans ?_
    linarith [hA₀ a b]
  have hB := (sum_integral_norm_oddDualField_sub_le 𝒟 Q μ hε h₂ hT₂ hrem).trans hβ
  have hres := Determinant.residual_le_split_trace oddTests energyWeight_pos D Lop oddDualField
    (shiftedResidual 𝒟.frozenField shiftedWeight μ (-1)) (shiftedIntermediate 𝒟 Q μ)
    memLp_oddDualField hS (memLp_shiftedIntermediate 𝒟 Q μ)
    (determinantField 𝒟.frozenField 𝒟.frozenField_scale_eq shiftedWeight) hφ hstrong ht
    hAsymm hAε hB hQ hgR hcert hδ h
  have h₁ := ContinuousLinearMap.le_of_opNorm_le _ hres x
  rw [sub_apply, Real.norm_eq_abs] at h₁
  have h₂ : |Lop ⟨reconstruction (determinantField 𝒟.frozenField 𝒟.frozenField_scale_eq
        shiftedWeight) (oddCoordinates oddTests energyWeight_pos h), reconstruction_mem hφ _⟩ x -
      coordTranspose (oddCoordinates oddTests energyWeight_pos)
        (oddCoordinates oddTests energyWeight_pos h) x| ≤ δ * ‖h‖ * ‖x‖ := h₁
  rw [apply_reconstruction_sub_coordTranspose oddTests energyWeight_pos Lop
    (determinantField 𝒟.frozenField 𝒟.frozenField_scale_eq shiftedWeight) hφ
    (shiftedResidual 𝒟.frozenField shiftedWeight μ (-1)) hS hstrong] at h₂
  exact h₂

end NavierStokes.Nonuniqueness.Shifted
