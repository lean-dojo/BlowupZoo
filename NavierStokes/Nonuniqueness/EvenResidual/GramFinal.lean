/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.EvenResidual.GramNodeRows
public import NavierStokes.Nonuniqueness.EvenResidual.GramFinalData
public import NavierStokes.Nonuniqueness.Determinant.ResidualGramFinal
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.IntermediateField

/-!
# The residual energies of the even fields less their intermediate tables

For the 19 even paper fields `F_a` at the refined profile and the negated intermediate tables `P_a`
(`evPTab`), the energies `∫ ‖L_Ū F_a + ∇π_a - T_{P_a}‖²` are at most `4π 22³ evFinalG a`
(**`integral_evResidual_le`**): the split form of the field is the energy over `4π 22³`, within the
split Gram error of the kernel sum (`abs_evResidual_sub_le_of_rows`), whose bound, with the kernel
sums (`abs_evKernelGram_sub_le`), the row errors (`evRowL1_node_le`, `evErrY_node_le`) and the
parameters of `NavierStokes.Nonuniqueness.EvenResidual.GramFinalData`, is checked in rational
arithmetic (`evFinalCheck_eq`).
For the frozen even fields and the intermediate fields this is the bound
`∫ ‖L_Ū φ_j + ∇π_j - P_j‖² ≤ 22³ evFinalG j`
(**`integral_frozenEvenFields_sub_intermediateField_le`**), the hypothesis `h₁` of
`even_residual_gram_of_intermediate`, and the bounds sum to at most `2.68 · 10⁻⁷`
(`sum_evT1_le`).
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.EvenResidual

open MeasureTheory PDE.Analysis Finset NavierStokes.SpectralProfile
open CAS.Analysis
open NavierStokes.Nonuniqueness.Determinant
open NavierStokes.Nonuniqueness.FiniteRank (tableField intermediateField intermediateTables
  frozenEvenFields paperEvenField integral_fieldOperator_frozenEvenFields_sub_intermediateField)
open NavierStokes.Nonuniqueness.FiniteRank.DecayingCoefficients (fieldOperator)

/-! ### The data of the bounds -/

/-- The upper bound of the kernel sum of the field `a`. -/
def evFinalK (a : ℕ) : ℚ := ((evGramCenter a : ℚ) + evGramRad) / 2 ^ 80

/-- The lower bound of the kernel defect sum of the field `a`. -/
def evFinalD (a : ℕ) : ℚ := ((evDefCenter a : ℚ) - evGramRad) / 2 ^ 80

/-- The upper bound of the absolute kernel defect sum of the field `a`. -/
def evFinalP (a : ℕ) : ℚ := (evDefAbsHi a : ℚ) / 2 ^ 80

/-- The velocity row error of the field `a`. -/
def evFinalEx (a : ℕ) : ℚ := (max (evErrRow a 0) (max (evErrRow a 1) (evErrRow a 2)) : ℕ) / 2 ^ 80

/-- The pressure row error of the field `a`. -/
def evFinalEy (a : ℕ) : ℚ := (max (evErrY a 0) (evErrY a 1) : ℕ) / 2 ^ 80

/-- The parameter `t` of the field `a`. -/
def evFinalT (a : ℕ) : ℚ := (evFinalTList.getD a 0 : ℕ) / 2 ^ 24

/-- The parameter `t'` of the field `a`. -/
def evFinalTp (a : ℕ) : ℚ := (evFinalTpList.getD a 0 : ℕ) / 2 ^ 24

/-- The bound of the split form of the field `a`. -/
def evFinalG (a : ℕ) : ℚ := (evFinalDiag.getD a 0 : ℕ) / 2 ^ 120

/-- The checks of the bounds. -/
def evFinalCheck : Bool := (List.range 19).all fun a ↦
  decide (0 < evFinalT a) && decide (0 < evFinalTp a) &&
    decide (evFinalK a + residualGramErrQ 0 0 (evFinalK a) (evFinalK a) (evFinalD a)
      (evFinalD a) (evFinalP a) (evFinalP a) (evFinalEx a) (evFinalEy a) (evFinalT a)
      (evFinalTp a) ≤ (1 - thetaEtaQ) * evFinalG a)

/-- All nineteen rational final checks pass: both auxiliary error parameters are positive and the
kernel upper bound plus the Gram error fits the proposed diagonal bound with the angular-weight
margin. -/
theorem evFinalCheck_eq : evFinalCheck = true := by decide +kernel

/-- For one stored field, extract positivity of its two auxiliary parameters and the rational
inequality that absorbs every row, kernel and defect error into its final diagonal allowance. -/
theorem evFinalCheck_field {a : ℕ} (ha : a < 19) :
    0 < evFinalT a ∧ 0 < evFinalTp a ∧
      evFinalK a + residualGramErrQ 0 0 (evFinalK a) (evFinalK a) (evFinalD a) (evFinalD a)
        (evFinalP a) (evFinalP a) (evFinalEx a) (evFinalEy a) (evFinalT a) (evFinalTp a) ≤
        (1 - thetaEtaQ) * evFinalG a := by
  have h := evFinalCheck_eq
  unfold evFinalCheck at h
  have h' := List.all_eq_true.mp h a (List.mem_range.mpr ha)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h'
  exact ⟨h'.1.1, h'.1.2, h'.2⟩

/-- The final velocity error allowance is the maximum of the three component row errors at scale
`2^-80`, hence bounds every component. -/
theorem evFinalRow_le (a : ℕ) : ∀ k < 3, (evErrRow a k : ℝ) / 2 ^ 80 ≤ ((evFinalEx a : ℚ) : ℝ) := by
  intro k hk
  have hm : evErrRow a k ≤ max (evErrRow a 0) (max (evErrRow a 1) (evErrRow a 2)) := by
    interval_cases k <;> omega
  unfold evFinalEx
  push_cast
  exact div_le_div_of_nonneg_right (by exact_mod_cast hm) (by positivity)

/-- The final pressure error allowance is the maximum of the two reduced-pressure row errors at
scale `2^-80`. -/
theorem evFinalPress_le (a : ℕ) : ∀ k < 2, (evErrY a k : ℝ) / 2 ^ 80 ≤ ((evFinalEy a : ℚ) : ℝ) := by
  intro k hk
  have hm : evErrY a k ≤ max (evErrY a 0) (evErrY a 1) := by interval_cases k <;> omega
  unfold evFinalEy
  push_cast
  exact div_le_div_of_nonneg_right (by exact_mod_cast hm) (by positivity)

/-- For a stored field, the upper endpoint of its certified kernel-Gram interval is the rational
bound `evFinalK`. -/
theorem evKernelGram_le_finalK {a : ℕ} (ha : a < 19) : evKernelGram a ≤ (evFinalK a : ℝ) := by
  have h := (abs_le.mp (abs_evKernelGram_sub_le ha)).2
  unfold evFinalK; push_cast; linarith

/-- For a stored field, the lower endpoint of its signed-defect interval gives the rational lower
bound used in the final Gram-error estimate. -/
theorem evFinalD_le {a : ℕ} (ha : a < 19) : (evFinalD a : ℝ) ≤ evKernelDefectSum a := by
  have h := (abs_le.mp (abs_evKernelDefectSum_sub_le ha)).1
  unfold evFinalD; push_cast; linarith

/-- For a stored field, the certified absolute-defect numerator gives the rational upper bound used
in the final error estimate. -/
theorem evKernelDefectAbs_le_finalP {a : ℕ} (ha : a < 19) :
    evKernelDefectAbs a ≤ (evFinalP a : ℝ) := by
  have h := evKernelDefectAbs_le ha
  unfold evFinalP; push_cast; exact h

/-! ### The energies -/

/-- The energy of an even field less its table is `4π 22³` times its split form. -/
theorem integral_evResidual_eq_splitForm (a : ℕ) :
    ∫ x, ‖fieldOperator refinedCandidate (paperEvenFieldN a) x - tableField 22 (evPTab a) x‖ ^ 2 =
      4 * Real.pi * 22 ^ 3 *
        splitForm (fun n : Fin 613 ↦ quarterSinWeight 612 n) (splitTau 1806) (splitPress 1 1806)
          (splitMix 1 1806) (evExactX a) (evExactY a) (evExactX a) (evExactY a) := by
  have hs : 0 < (paperEvenFieldN a).scale := by rw [paperEvenFieldN_scale]; norm_num
  have hA : refinedCandidate.scale = (paperEvenFieldN a).scale := by
    rw [paperEvenFieldN_scale]; rfl
  have hint := integral_sq_fieldOperator_sub_eq_evSplitForm (B := paperEvenFieldN a)
    (A := refinedCandidate) hs hA (velocityParity_evPTab a) (Nn := 1806) (P := 612)
    (by norm_num) (by norm_num)
  rw [paperEvenFieldN_scale] at hint
  rw [hint]
  rfl

/-- **The bound of the split form of an even field.** -/
theorem evSplitForm_le {a : ℕ} (ha : a < 19) :
    splitForm (fun n : Fin 613 ↦ quarterSinWeight 612 n) (splitTau 1806) (splitPress 1 1806)
        (splitMix 1 1806) (evExactX a) (evExactY a) (evExactX a) (evExactY a) ≤
      (evFinalG a : ℝ) := by
  obtain ⟨ht, htp, hchk⟩ := evFinalCheck_field ha
  have h := abs_evResidual_sub_le_of_rows ha (evFinalRow_le a) (evFinalPress_le a)
    (t := (evFinalT a : ℝ)) (t' := (evFinalTp a : ℝ)) (by exact_mod_cast ht)
    (by exact_mod_cast htp)
  rw [integral_evResidual_eq_splitForm a, ← mul_sub, abs_mul,
    abs_of_pos (by positivity : (0 : ℝ) < 4 * Real.pi * 22 ^ 3)] at h
  have h2 := le_of_mul_le_mul_left h (by positivity : (0 : ℝ) < 4 * Real.pi * 22 ^ 3)
  rw [residualGramErr_split] at h2
  have hex0 : (0 : ℝ) ≤ ((evFinalEx a : ℚ) : ℝ) := by unfold evFinalEx; positivity
  have hey0 : (0 : ℝ) ≤ ((evFinalEy a : ℚ) : ℝ) := by unfold evFinalEy; positivity
  have hQ := residualGramErr_le_Q (Ga := 0) (Gb := 0) (Ga' := 0) (Gb' := 0)
    (Ka := evKernelGram a) (Kb := evKernelGram a) (Da := evKernelDefectSum a)
    (Db := evKernelDefectSum a) (Pa := evKernelDefectAbs a) (Pb := evKernelDefectAbs a)
    (ex := ((evFinalEx a : ℚ) : ℝ)) (ey := ((evFinalEy a : ℚ) : ℝ))
    (Ka' := evFinalK a) (Kb' := evFinalK a) (Da' := evFinalD a) (Db' := evFinalD a)
    (Pa' := evFinalP a) (Pb' := evFinalP a) (ex' := evFinalEx a) (ey' := evFinalEy a)
    (t := evFinalT a) (t' := evFinalTp a) (by norm_num) (by norm_num)
    (by linarith [evKernelGram_le_finalK ha, evFinalD_le ha])
    (by linarith [evKernelGram_le_finalK ha, evFinalD_le ha])
    (evKernelDefectAbs_le_finalP ha) (evKernelDefectAbs_le_finalP ha) hex0 hey0 le_rfl le_rfl
    ht htp
  have hchk' : ((evFinalK a + residualGramErrQ 0 0 (evFinalK a) (evFinalK a) (evFinalD a)
      (evFinalD a) (evFinalP a) (evFinalP a) (evFinalEx a) (evFinalEy a) (evFinalT a)
      (evFinalTp a) : ℚ) : ℝ) ≤ (((1 - thetaEtaQ) * evFinalG a : ℚ) : ℝ) := by
    exact_mod_cast hchk
  push_cast at hchk'
  rw [← thetaEta_eq] at hchk'
  have hK := evKernelGram_le_finalK ha
  have hη : thetaEta < 1 := thetaEta_lt_one
  have hab := (abs_le.mp h2).2
  nlinarith

/-- **The residual energy of an even field less its table.** -/
theorem integral_evResidual_le {a : ℕ} (ha : a < 19) :
    ∫ x, ‖fieldOperator refinedCandidate (paperEvenFieldN a) x - tableField 22 (evPTab a) x‖ ^ 2 ≤
      4 * Real.pi * 22 ^ 3 * (evFinalG a : ℝ) := by
  rw [integral_evResidual_eq_splitForm]
  exact mul_le_mul_of_nonneg_left (evSplitForm_le ha) (by positivity)

/-- The bound `T₁ j` of the residual energy of the frozen even field `j` less its intermediate
field. -/
def evT1 (j : Fin 19) : ℚ := 22 ^ 3 * evFinalG j

/-- **The hypothesis `h₁` of `even_residual_gram_of_intermediate`.** -/
theorem integral_frozenEvenFields_sub_intermediateField_le (j : Fin 19) :
    ∫ x, ‖fieldOperator frozenCandidate (frozenEvenFields j) x - intermediateField j x‖ ^ 2 ≤
      (evT1 j : ℝ) := by
  rw [integral_fieldOperator_frozenEvenFields_sub_intermediateField]
  have hF : paperEvenFieldN j = paperEvenField j := by
    unfold paperEvenFieldN; rw [dite_eq_left j.isLt]
  have hP : evPTab j = fun k ↦ -intermediateTables j k := by
    funext k
    unfold evPTab interCoeffsN intermediateTables
    rw [dite_eq_left j.isLt]
  have h := integral_evResidual_le j.isLt
  rw [hF, hP] at h
  have hπ : (0 : ℝ) < 4 * Real.pi := by positivity
  calc (4 * Real.pi)⁻¹ * ∫ x, ‖fieldOperator frozenCandidate (paperEvenField j) x -
          tableField 22 (fun k ↦ -intermediateTables j k) x‖ ^ 2
      ≤ (4 * Real.pi)⁻¹ * (4 * Real.pi * 22 ^ 3 * (evFinalG j : ℝ)) :=
        mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hπ.le)
    _ = (evT1 j : ℝ) := by
        unfold evT1
        push_cast
        field_simp

/-- **The sum of the bounds.** -/
theorem sum_evT1_le : ∑ j, (evT1 j : ℝ) ≤ 268 / 10 ^ 9 := by
  have h : ∑ j, evT1 j ≤ 268 / 10 ^ 9 := by
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, evT1, evFinalG, evFinalDiag]
    norm_num
  have h' : ((∑ j, evT1 j : ℚ) : ℝ) ≤ ((268 / 10 ^ 9 : ℚ) : ℝ) := by exact_mod_cast h
  push_cast at h'
  exact h'

end NavierStokes.Nonuniqueness.EvenResidual
