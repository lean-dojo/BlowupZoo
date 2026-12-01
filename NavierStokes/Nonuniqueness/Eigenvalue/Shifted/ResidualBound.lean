/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.ResidualTableGram
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.ResidualSplit
public import NavierStokes.Nonuniqueness.Ball.QGram.OddTableResidual
public import CAS.Numerics.SandwichCheck

/-!
# The residual bound of a shifted family from its certificates

`shiftedResidual_pairing_le` with everything but the Gram enclosure of the residuals of the
stored fields less their tables discharged (**`shiftedResidual_pairing_le_of_remainder`**): the
ball energies of the route at `μ = 0` (`Ball.oddTab_hy`, `Ball.oddTab_hsum`), the energies of the
remainder fields at `π³ 22³ / 4 · 3 · 301 · 150 · 2^-72`, Young's inequality with `ε = 1/200`
and the summed energies `β = shiftedBetaNum / 2^60 ≈ 4.046 · 10^-6` (`shiftedBeta_le`), the dual
Gram enclosure `res_hQ`, and `t = 8`.

The remaining hypotheses from checked data, for a residual certificate `ℛ` of a family whose
table rows are the rows `Q` (`ℛ.kernel.dataRow (4 + k) = Q k`):

* the Gram enclosure of the residuals of the stored fields less their tables
  (`abs_integral_inner_tableResidual_sub_le`);
* integer midpoints `A / 2^60` within `2^-50` of the weighted centers
  `16 k 22³ gramCenter a b / 2^80` at both ends `k = ampKLo a b`, `ampKHi a b` of the range of
  `κ_a κ_b` (`midpointsOk`, `abs_weighted_residualCenter_sub_le`);
* the weighted radii at most `ε` (`weighted_residualRadius_le`) with
  `ε + 2^-50 ≤ εA = e / 2^60`;
* the sandwich certificate `g R - R Q R ⪰ 0` for the split matrix
  `R = 9 (A + 25 εA 1) + (9/8) β 1` at `2^-63` (`splitNumerator`, `shiftedSplitMatrix_eq`) and
  the dual Gram bound `Q` at `2^-30`, with `g = g' / 2^40`;
* `√g / ω ≤ δ` with `ω = Frozen.energyWeight` (`deltaOk`).

They give the residual bound of the frozen fields of the family with the weights `4 κ_j` at the
shift `μ` (**`shiftedResidual_pairing_le_of_certificate`**), the hypothesis of
`exists_unstable_eigen_mem_Ioo_of_fields`.
-/

@[expose] public noncomputable section

open MeasureTheory SobolevSpace SobolevSpace.GraphSpace PDE.Analysis.Operator
open NavierStokes.SpectralProfile NavierStokes.Nonuniqueness.FiniteRank
open scoped Sobolev RealInnerProductSpace Matrix

namespace NavierStokes.Nonuniqueness.Shifted

open NavierStokes.Selfsimilar NavierStokes.Nonuniqueness.Eigenvalue CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (dyadicMatrix shiftDiagNumerator
  dyadicMatrix_shiftDiagNumerator)

set_option linter.missingDocs true

/-- The numerator at `2^-60` of the bound `β ≈ 4.046 · 10^-6` of the summed energies of the dual
fields less the intermediate fields of a shifted family. -/
def shiftedBetaNum : ℤ := 4664187071105

/-- The ball energies of the compensated dual fields less the frozen tables, from the node values
of the route at `μ = 0`. -/
theorem integral_ball_oddTable_sub_le (a : Fin 25) :
    ∫ x in Metric.ball (0 : ℝ^3) 32,
      ‖Determinant.compensatedOddEigenfunction publishedCompensation a x -
          oddFrozenTable a x‖ ^ 2 ≤ ballRuleBound (Ball.oddTabY a a) (Ball.oddTabE a a) := by
  have h := Determinant.abs_integral_ball_oddTable_sub_le a (Ball.oddTabY a a) (Ball.oddTabE a a)
    (Ball.oddTab_hy a)
  unfold ballRuleBound
  have := (abs_le.mp h).2
  change (∫ x in Metric.ball (0 : ℝ^3) 32,
      ‖Determinant.compensatedOddEigenfunction publishedCompensation a x -
    Determinant.oddTableField 22 (Determinant.frozenP a) x‖ ^ 2) ≤ _
  linarith

/-- The summed energies with `ε = 1/200` and the remainder fields at `2^-36` per coefficient. -/
theorem shiftedBeta_le :
    (1 + 1 / 200) * ((resBetaNum : ℝ) / 2 ^ 60) + (1 + 1 / (1 / 200)) * (4 / Real.pi * 26 *
      (Real.pi ^ 3 * 22 ^ 3 / 4 * (3 * 301 * 150 * (1 / 2 ^ 36) ^ 2))) ≤
      (shiftedBetaNum : ℝ) / 2 ^ 60 := by
  have hπ := Real.pi_pos
  have hπ4 := Real.pi_le_four
  have e : 4 / Real.pi * 26 * (Real.pi ^ 3 * 22 ^ 3 / 4 * (3 * 301 * 150 * (1 / 2 ^ 36) ^ 2)) =
      Real.pi ^ 2 * (26 * 22 ^ 3 * (3 * 301 * 150) / 2 ^ 72) := by
    field_simp
  have h2 : Real.pi ^ 2 ≤ 16 := by nlinarith
  rw [e]
  unfold resBetaNum shiftedBetaNum
  push_cast
  nlinarith

/-- The split matrix `9 (A₀ + 25 εA 1) + (9/8) β 1` of a shifted family, `t = 8`,
`β = shiftedBetaNum / 2^60`. -/
def shiftedSplitMatrix (A₀ : Matrix (Fin 25) (Fin 25) ℝ) (εA : ℝ) : Matrix (Fin 25) (Fin 25) ℝ :=
  (1 + (8 : ℝ)) • (A₀ + (((25 : ℕ) : ℝ) * εA) • 1) +
    ((1 + 1 / (8 : ℝ)) * ((shiftedBetaNum : ℝ) / 2 ^ 60)) • 1

/-- The bound `Q₀ + 25 εQ 1` of the Gram matrix of the dual fields (`res_hQ`). -/
def dualGramBound : Matrix (Fin 25) (Fin 25) ℝ :=
  dyadicMatrix ampQ 30 + (((25 : ℕ) : ℝ) * ((ampEQ : ℝ) / 2 ^ 30)) • 1

section Split

variable (𝒟 : TableFamily) (Q : ℕ → ℕ → ℕ) (μ : ℝ)

/-- **The residual of a shifted family from its Gram enclosure.** `shiftedResidual_pairing_le`
with the ball energies of the route at `μ = 0`, the remainder fields at `2^-36` per coefficient,
`ε = 1/200`, `β = shiftedBetaNum / 2^60`, the dual Gram enclosure `res_hQ` and `t = 8`. -/
theorem shiftedResidual_pairing_le_of_remainder {C E : ℕ → ℕ → ℝ}
    (hR : ∀ a b : ℕ, a ≤ b → b < 25 →
      |(∫ x, ⟪tableResidual 𝒟 Q a x, tableResidual 𝒟 Q b x⟫) - C a b| ≤ E a b)
    (hrem : ∀ a : Fin 25, ∫ x, ‖remainderField 𝒟 Q μ a x‖ ^ 2 ≤
      Real.pi ^ 3 * 22 ^ 3 / 4 * (3 * 301 * 150 * (1 / 2 ^ 36) ^ 2))
    {A₀ : Matrix (Fin 25) (Fin 25) ℝ} {εA gR δ : ℝ} (hAsymm : A₀.IsSymm)
    (hA₀ : ∀ a b : Fin 25, |shiftedWeight a * shiftedWeight b * Ball.eigenvectorNormalization ^ 2 *
        C (min a b) (max a b) - A₀ a b| + |shiftedWeight a * shiftedWeight b| *
        Ball.eigenvectorNormalization ^ 2 * E (min a b) (max a b) ≤ εA) (hgR : 0 ≤ gR)
    (hcert : ∀ v : Fin 25 → ℝ, 0 ≤ ∑ i, ∑ j, (gR * shiftedSplitMatrix A₀ εA i j -
      (Frozen.energyWeight : ℝ)⁻¹ * (shiftedSplitMatrix A₀ εA * dualGramBound *
        shiftedSplitMatrix A₀ εA) i j) * v i * v j)
    (hδ : √(gR * (Frozen.energyWeight : ℝ)⁻¹) ≤ δ) :
    ∃ p : ℝ, ∀ h x : oddTests.weighted Frozen.energyWeight,
      |⟪∑ j, oddCoordinates oddTests energyWeight_pos h j •
          (massField (shiftedResidual 𝒟.frozenField shiftedWeight μ p j)
            (memLp_shiftedResidual 𝒟.frozenField 𝒟.frozenField_scale_eq shiftedWeight μ p j) -
            massField (oddDualField j) (memLp_oddDualField j)),
        oddTests.weightedMass energyWeight_pos x⟫| ≤ δ * ‖h‖ * ‖x‖ :=
  shiftedResidual_pairing_le 𝒟 Q μ hR (by norm_num) (by norm_num : (0 : ℝ) < 1 / 200) hAsymm
    hA₀ integral_ball_oddTable_sub_le Ball.oddTab_hsum hrem shiftedBeta_le res_hQ hgR hcert hδ

end Split

variable {𝒟 : TableFamily} (ℛ : ResidualCertificate 𝒟)

/-- The check that the midpoints `A / 2^60` are within `2^-50` of the weighted centers
`16 k 22³ gramCenter a b / 2^80` at both ends `k = ampKLo a b`, `ampKHi a b` of the range of the
products of the dual weights. -/
def midpointsOk (A : Fin 25 → Fin 25 → ℤ) : Bool :=
  (List.finRange 25).all fun a ↦ (List.finRange 25).all fun b ↦
    decide (|16 * ampKLo a b * (22 ^ 3 *
          (gramCenter ℛ.toResidualGrams (min (a : ℕ) b) (max (a : ℕ) b) : ℚ) / 2 ^ 80) -
        (A a b : ℚ) / 2 ^ 60| ≤ 1 / 2 ^ 50 ∧
      |16 * ampKHi a b * (22 ^ 3 *
          (gramCenter ℛ.toResidualGrams (min (a : ℕ) b) (max (a : ℕ) b) : ℚ) / 2 ^ 80) -
        (A a b : ℚ) / 2 ^ 60| ≤ 1 / 2 ^ 50)

/-- **The weighted centers about the midpoints.** With the weights `σ_j = 4 κ_j` and
`c² = (4π)⁻¹`, the weighted centers `σ_a σ_b c² residualCenter` are within `2^-50` of the
midpoints `A / 2^60` when the check passes. -/
theorem abs_weighted_residualCenter_sub_le {A : Fin 25 → Fin 25 → ℤ}
    (hA : midpointsOk ℛ A = true) (a b : Fin 25) :
    |shiftedWeight a * shiftedWeight b * Ball.eigenvectorNormalization ^ 2 *
        residualCenter ℛ (min a b) (max a b) - dyadicMatrix A 60 a b| ≤ 1 / 2 ^ 50 := by
  unfold midpointsOk at hA
  rw [List.all_eq_true] at hA
  have h2 := hA a (List.mem_finRange a)
  rw [List.all_eq_true] at h2
  obtain ⟨hlo, hhi⟩ := of_decide_eq_true (h2 b (List.mem_finRange b))
  have hlo' := (Rat.cast_le (K := ℝ)).mpr hlo
  have hhi' := (Rat.cast_le (K := ℝ)).mpr hhi
  push_cast at hlo' hhi'
  obtain ⟨hk1, hk2⟩ := oddDualWeight_mul_mem a b
  have e : shiftedWeight a * shiftedWeight b * Ball.eigenvectorNormalization ^ 2 *
      residualCenter ℛ (min a b) (max a b) - dyadicMatrix A 60 a b =
      oddDualWeight a * oddDualWeight b * (16 * (22 ^ 3 *
        (gramCenter ℛ.toResidualGrams (min (a : ℕ) b) (max (a : ℕ) b) : ℝ) / 2 ^ 80)) -
        (A a b : ℝ) / 2 ^ 60 := by
    rw [Ball.eigenvectorNormalization_sq]
    simp only [residualCenter, shiftedWeight, dyadicMatrix, Matrix.of_apply]
    field_simp
    ring
  rw [e]
  rw [abs_le] at hlo' hhi' ⊢
  rcases le_total 0 (16 * (22 ^ 3 *
      (gramCenter ℛ.toResidualGrams (min (a : ℕ) b) (max (a : ℕ) b) : ℝ) / 2 ^ 80)) with hX | hX
  · have h1 := mul_le_mul_of_nonneg_right hk1 hX
    have h2 := mul_le_mul_of_nonneg_right hk2 hX
    constructor <;> nlinarith
  · have h1 := mul_le_mul_of_nonpos_right hk1 hX
    have h2 := mul_le_mul_of_nonpos_right hk2 hX
    constructor <;> nlinarith

/-- The numerators at `2^-63` of the split matrix `R = 9 (A + 25 εA 1) + (9/8) β 1` with
`A = A' / 2^60`, `εA = e / 2^60` and `β = shiftedBetaNum / 2^60`. -/
def splitNumerator (A : Fin 25 → Fin 25 → ℤ) (e : ℤ) : Fin 25 → Fin 25 → ℤ :=
  shiftDiagNumerator (fun i j ↦ 72 * A i j) (1800 * e + 9 * shiftedBetaNum)

/-- The split matrix of the midpoints `A / 2^60` and of `εA = e / 2^60` as the dyadic matrix
`splitNumerator A e / 2^63`. -/
theorem shiftedSplitMatrix_eq (A : Fin 25 → Fin 25 → ℤ) (e : ℤ) :
    shiftedSplitMatrix (dyadicMatrix A 60) ((e : ℝ) / 2 ^ 60) =
      dyadicMatrix (splitNumerator A e) 63 := by
  ext i j
  simp only [shiftedSplitMatrix, dyadicMatrix, splitNumerator, shiftDiagNumerator,
    Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.of_apply, smul_eq_mul]
  split_ifs <;> push_cast <;> ring

/-- **The sandwich certificate of the split.** -/
theorem quadForm_shiftedSplitMatrix_nonneg {A RQ L : Fin 25 → Fin 25 → ℤ} {d : Fin 25 → ℕ}
    {e g : ℤ} (h : sandwichCheck (shiftDiagNumerator ampQ ((25 : ℕ) * ampEQ)) (splitNumerator A e)
      RQ L d g 30 63 40 0 = true) (v : Fin 25 → ℝ) :
    0 ≤ ∑ i, ∑ j, ((g : ℝ) / 2 ^ 40 / (Frozen.energyWeight : ℝ) *
        shiftedSplitMatrix (dyadicMatrix A 60) ((e : ℝ) / 2 ^ 60) i j -
      (Frozen.energyWeight : ℝ)⁻¹ * (shiftedSplitMatrix (dyadicMatrix A 60) ((e : ℝ) / 2 ^ 60) *
        dualGramBound * shiftedSplitMatrix (dyadicMatrix A 60) ((e : ℝ) / 2 ^ 60)) i j) *
          v i * v j := by
  have hc : (0 : ℝ) < (Frozen.energyWeight : ℝ) := by unfold Frozen.energyWeight; norm_num
  have hs := quadForm_sandwich_nonneg_of_sandwichCheck h v
  rw [shiftedSplitMatrix_eq, dualGramBound, ← dyadicMatrix_shiftDiagNumerator]
  have heq : ∑ i, ∑ j, ((g : ℝ) / 2 ^ 40 / (Frozen.energyWeight : ℝ) *
        dyadicMatrix (splitNumerator A e) 63 i j - (Frozen.energyWeight : ℝ)⁻¹ *
        (dyadicMatrix (splitNumerator A e) 63 *
          dyadicMatrix (shiftDiagNumerator ampQ ((25 : ℕ) * ampEQ)) 30 *
          dyadicMatrix (splitNumerator A e) 63) i j) * v i * v j =
      (Frozen.energyWeight : ℝ)⁻¹ * ∑ i, ∑ j, ((g : ℝ) / 2 ^ 40 *
        dyadicMatrix (splitNumerator A e) 63 i j - (dyadicMatrix (splitNumerator A e) 63 *
          dyadicMatrix (shiftDiagNumerator ampQ ((25 : ℕ) * ampEQ)) 30 *
          dyadicMatrix (splitNumerator A e) 63) i j) * v i * v j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    field_simp
  rw [heq]
  exact mul_nonneg (inv_nonneg.mpr hc.le) hs

/-- The check that `δ ≥ √(g / 2^40) / ω`, `ω = Frozen.energyWeight`, with `g ≥ 0` and `δ ≥ 0`. -/
def deltaOk (g : ℤ) (δ : ℚ) : Bool :=
  decide (0 ≤ g ∧ 0 ≤ δ ∧ (g : ℚ) / 2 ^ 40 ≤ (δ * Frozen.energyWeight) ^ 2)

/-- The bound `√(g / 2^40) / ω ≤ δ` of the residual from a passing `deltaOk`. -/
theorem sqrt_le_of_deltaOk {g : ℤ} {δ : ℚ} (h : deltaOk g δ = true) :
    √((g : ℝ) / 2 ^ 40 / (Frozen.energyWeight : ℝ) * (Frozen.energyWeight : ℝ)⁻¹) ≤ δ := by
  obtain ⟨hg, hδ, hgδ⟩ := of_decide_eq_true h
  have hω : (0 : ℝ) < (Frozen.energyWeight : ℝ) := by unfold Frozen.energyWeight; norm_num
  have hgδ' : (g : ℝ) / 2 ^ 40 ≤ ((δ : ℝ) * (Frozen.energyWeight : ℝ)) ^ 2 := by
    exact_mod_cast hgδ
  rw [← Real.sqrt_sq (by exact_mod_cast hδ : (0 : ℝ) ≤ δ)]
  refine Real.sqrt_le_sqrt ?_
  calc (g : ℝ) / 2 ^ 40 / (Frozen.energyWeight : ℝ) * (Frozen.energyWeight : ℝ)⁻¹ =
        (g : ℝ) / 2 ^ 40 / (Frozen.energyWeight : ℝ) ^ 2 := by
        field_simp
    _ ≤ ((δ : ℝ) * (Frozen.energyWeight : ℝ)) ^ 2 / (Frozen.energyWeight : ℝ) ^ 2 := by gcongr
    _ = (δ : ℝ) ^ 2 := by field_simp

/-- **The residual of a shifted family from its certificates.** The Gram enclosure of the
residuals of the stored fields less their tables `Q`, midpoints `A / 2^60` within `2^-50` of the
weighted centers, weighted radii at most `ε` with `ε + 2^-50 ≤ e / 2^60`, the sandwich
certificate of the split and `√g / ω ≤ δ` give the residual bound of the frozen fields of the
family with the weights `4 κ_j` at the shift `μ`. -/
theorem shiftedResidual_pairing_le_of_certificate (hℛ : ℛ.Checked) {Q : ℕ → ℕ → ℕ}
    (hQ : ∀ k < 3, ∀ m < 301, ℛ.kernel.dataRow (4 + k) m = Q k m) {μ : ℝ}
    (hrem : ∀ a : Fin 25, ∫ x, ‖remainderField 𝒟 Q μ a x‖ ^ 2 ≤
      Real.pi ^ 3 * 22 ^ 3 / 4 * (3 * 301 * 150 * (1 / 2 ^ 36) ^ 2))
    {A RQ L : Fin 25 → Fin 25 → ℤ} {d : Fin 25 → ℕ} {e g : ℤ} {ε δ : ℚ}
    (hA : midpointsOk ℛ A = true) (hAsymm : ∀ i j, A i j = A j i)
    (hε : ∀ a b : Fin 25, |shiftedWeight a * shiftedWeight b| *
      Ball.eigenvectorNormalization ^ 2 * residualRadius ℛ (min a b) (max a b) ≤ (ε : ℝ))
    (hεA : ε + 1 / 2 ^ 50 ≤ (e : ℚ) / 2 ^ 60)
    (hcheck : sandwichCheck (shiftDiagNumerator ampQ ((25 : ℕ) * ampEQ)) (splitNumerator A e)
      RQ L d g 30 63 40 0 = true) (hδ : deltaOk g δ = true) :
    ∃ p : ℝ, ∀ h x : oddTests.weighted Frozen.energyWeight,
      |⟪∑ j, oddCoordinates oddTests energyWeight_pos h j •
          (massField (shiftedResidual 𝒟.frozenField shiftedWeight μ p j)
            (memLp_shiftedResidual 𝒟.frozenField 𝒟.frozenField_scale_eq shiftedWeight μ p j) -
            massField (oddDualField j) (memLp_oddDualField j)),
        oddTests.weightedMass energyWeight_pos x⟫| ≤ δ * ‖h‖ * ‖x‖ := by
  have hεA' := (Rat.cast_le (K := ℝ)).mpr hεA
  push_cast at hεA'
  have hg : (0 : ℝ) ≤ (g : ℝ) / 2 ^ 40 / (Frozen.energyWeight : ℝ) := by
    obtain ⟨hg, -, -⟩ := of_decide_eq_true hδ
    have : (0 : ℝ) ≤ g := by exact_mod_cast hg
    unfold Frozen.energyWeight
    positivity
  refine shiftedResidual_pairing_le_of_remainder 𝒟 Q μ
    (abs_integral_inner_tableResidual_sub_le ℛ hℛ hQ) hrem
    (Matrix.IsSymm.ext fun i j ↦ by simp only [dyadicMatrix, Matrix.of_apply, hAsymm])
    (fun a b ↦ ?_) hg (quadForm_shiftedSplitMatrix_nonneg hcheck) (sqrt_le_of_deltaOk hδ)
  have h1 := abs_weighted_residualCenter_sub_le ℛ hA a b
  have h2 := hε a b
  linarith

end NavierStokes.Nonuniqueness.Shifted
