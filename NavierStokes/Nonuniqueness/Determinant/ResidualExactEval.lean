/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.Determinant.ResidualExactProducts
public import NavierStokes.Nonuniqueness.Determinant.ResidualSplitP

/-!
# The stored table `P` and the Laurent evaluation of the residual rows

The subtracted table `P` of the field `a` in a kernel `K` is `storedP K a k`, the table `oddPTable`
of the coefficients `storedPCoeff K a` read at the degrees of the residual tables; it has the
parities of the odd velocity residual (`oddVelocityParity_storedP`). The evaluation `laurentEval` of
rows is linear (`laurentEval_rowCombination`, `laurentEval_sub`) and depends only on the window
(`laurentEval_congr`, `laurentSin_congr`, and `Laurent.laurentCos_congr` for the cosine
series), the angular modes of `P` are Laurent series (`oddThetaMode_eq_laurentEval`), and the
profile series and combinations vanish at `β = 0` (`profSeriesRow_beta_zero`,
`comboRowEx_beta_zero`). The evaluation of the exact residual rows of a family is
`NavierStokes.Nonuniqueness.Eigenvalue.Shifted.ResidualExactEval`.
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.Determinant

open PDE.Analysis PDE.Analysis.TrigPoly2 Finset FiniteRank FiniteRank.OddCoefficients
  NavierStokes.SpectralProfile
  ResidualRows

/-! ### The table `P` -/

/-- The subtracted table `P` of the field `a` in the kernel `K` at the degrees of the residual
tables. -/
def storedP (K : ResidualKernel) (a : ℕ) (k : Fin 3) :
    TrigPoly2 (2 * 1200 + 1 + (2 * 300 + 3) + 3) (2 * 150 + 2 * 150 + 1) ℝ :=
  (oddPTable (storedPCoeff K a) k).resize

/-- **The table `P` has the parities of the odd velocity residual.** -/
theorem oddVelocityParity_storedP (K : ResidualKernel) (a : ℕ) :
    OddVelocityParity fun k ↦ storedP K a k :=
  oddVelocityParity_oddPTable (storedPCoeff K a) (by norm_num) (by norm_num)

/-! ### Laurent rows -/

/-- `laurentEval` of a difference of rows is the difference of their `laurentEval`. -/
theorem laurentEval_sub (b : Bool) (T : ℕ) (f g : ℕ → ℝ) (θ : ℝ) :
    laurentEval b T (fun i ↦ f i - g i) θ = laurentEval b T f θ - laurentEval b T g θ := by
  cases b <;> simp [laurentEval, laurentCos, laurentSin, sub_mul, sum_sub_distrib]

/-- Rows that agree on the window `2T + 1` have the same `laurentEval`. -/
theorem laurentEval_congr {b : Bool} {T : ℕ} {f g : ℕ → ℝ} (h : ∀ i < 2 * T + 1, f i = g i)
    (θ : ℝ) : laurentEval b T f θ = laurentEval b T g θ := by
  cases b <;>
    simp only [laurentEval, laurentCos, laurentSin, Bool.cond_true, Bool.cond_false] <;>
    exact sum_congr rfl fun i hi ↦ by rw [h i (mem_range.mp hi)]

/-- The angular mode `l` of the component `k` of the table `P` is the Laurent series of the
row `pThetaRow k l`, a cosine series for `k = 0` and a sine series otherwise. -/
theorem oddThetaMode_eq_laurentEval (k : Fin 3) (l : Fin 150) (θ : ℝ) :
    oddThetaMode k l θ = laurentEval (resIsCos k) 300 (pThetaRow k l) θ := by
  fin_cases k
  · have h := laurentCos_pressureLaurent (L := 150) l θ
    simp only [oddThetaMode, thetaKind, oddThetaFreq] at h ⊢
    norm_num at h ⊢
    simp only [laurentEval, resIsCos, pThetaRow, Fin.isValue, Fin.val_zero, beq_self_eq_true,
      Bool.cond_true]
    exact h.symm
  · have h := laurentSin_profSwirlLaurent (L := 150) l θ
    simp only [oddThetaMode, thetaKind, oddThetaFreq] at h ⊢
    norm_num at h ⊢
    simp only [laurentEval, resIsCos, pThetaRow, Fin.isValue, Fin.val_one, Nat.reduceBEq,
      Bool.cond_false]
    exact h.symm
  · have h := laurentSin_swirlLaurent (L := 150) l θ
    simp only [oddThetaMode, thetaKind, oddThetaFreq] at h ⊢
    norm_num at h ⊢
    simp only [laurentEval, resIsCos, pThetaRow, Fin.isValue, Fin.val_two, Nat.reduceBEq,
      Bool.cond_false]
    exact h.symm

/-! ### The node `β = 0` -/

/-- The shift of the zero row is the zero row. -/
theorem laurentShift_zero_fun (T d : ℕ) : laurentShift T d (0 : ℕ → ℝ) = 0 := by
  funext i
  simp [laurentShift]

/-- The Laurent product with the zero row on the left is the zero row. -/
theorem laurentConv_zero_left (T S : ℕ) (g : ℕ → ℝ) : laurentConv T S (0 : ℕ → ℝ) g = 0 := by
  funext i
  simp [laurentConv]

/-- The Laurent product with the zero row on the right is the zero row. -/
theorem laurentConv_zero_right (T S : ℕ) (f : ℕ → ℝ) : laurentConv T S f (0 : ℕ → ℝ) = 0 := by
  funext i
  simp [laurentConv]

/-- The profile rows of the modes `sin ((2m+1)β)` vanish at `β = 0`. -/
private theorem profRow_sinMode_zero (k : ℕ) (l : Fin 150) :
    profRow refinedCandidate k sinMode l 0 = 0 := by
  unfold profRow
  split <;> simp [sinMode]

/-- The profile series `p < 11` vanish at `β = 0`. -/
theorem profSeriesRow_beta_zero {p : ℕ} (hp : p < 11) : profSeriesRow 0 p = 0 := by
  interval_cases p <;> funext i <;>
    simp [profSeriesRow, profU, profW, profDθ, profQ, rowCombination, profRow_sinMode_zero]

/-- The profile combinations `g < 14` vanish at `β = 0`. -/
theorem comboRowEx_beta_zero {g : ℕ} (hg : g < 14) : comboRowEx 0 g = 0 := by
  have P := fun p (hp : p < 11) ↦ profSeriesRow_beta_zero hp
  interval_cases g <;>
    simp only [comboRowEx_zero, comboRowEx_one, comboRowEx_two, comboRowEx_three,
      comboRowEx_four, comboRowEx_five, comboRowEx_six, comboRowEx_seven, comboRowEx_eight,
      comboRowEx_nine, comboRowEx_ten, comboRowEx_eleven, comboRowEx_twelve, comboRowEx_thirteen,
      P _ (by norm_num : 0 < 11), P _ (by norm_num : 1 < 11), P _ (by norm_num : 2 < 11),
      P _ (by norm_num : 3 < 11), P _ (by norm_num : 4 < 11), P _ (by norm_num : 5 < 11),
      P _ (by norm_num : 6 < 11), P _ (by norm_num : 7 < 11), P _ (by norm_num : 8 < 11),
      P _ (by norm_num : 9 < 11), P _ (by norm_num : 10 < 11), smul_zero, add_zero,
      laurentShift_zero_fun, laurentConv_zero_left]

/-! ### Congruence of the cosine and sine series -/

/-- Rows that agree on the window `2T + 1` have the same sine series. -/
theorem laurentSin_congr {T : ℕ} {f g : ℕ → ℝ} (h : ∀ i < 2 * T + 1, f i = g i) (θ : ℝ) :
    laurentSin T f θ = laurentSin T g θ :=
  sum_congr rfl fun i hi ↦ by rw [h i (mem_range.mp hi)]

end NavierStokes.Nonuniqueness.Determinant
