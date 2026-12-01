/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.Determinant.ResidualExactEval
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.ResidualExactProducts
import NavierStokes.Nonuniqueness.Profile.FiniteRank.Laurent.Product

/-!
# The exact residual rows of a family evaluate to the residual tables less the table

For the data rows `R : ResidualData 𝒟` of a family, as in
`NavierStokes.Nonuniqueness.Determinant.ResidualExactEval`: the subtracted table of the field `a` is
`storedP R.kernel a k`, the table `oddPTable` of the coefficients `storedPCoeff R.kernel a` read at
the degrees of the residual tables, with the parities of the odd velocity residual
(`oddVelocityParity_storedP`), and it is the series `tableRow R a k β` on the window `601`
(`eval_storedP`). At every node `β_j`, `j ≤ 1806`, the velocity residual of the field `𝒟.fieldN a`
less the table is the row of the kernel placed at the Laurent slots `2q + kParity k`
(`eval_velSubTrig_storedP_node`), and the reduced pressure gradients are the cosine and sine series
of the field series `14` and `15` (`eval_reducedPressureGradientTrig_zero_expandRow` and its
companions).
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.Shifted

open Determinant
open PDE.Analysis PDE.Analysis.TrigPoly2 Finset FiniteRank FiniteRank.OddCoefficients
  NavierStokes.SpectralProfile
  ResidualRows

variable {𝒟 : TableFamily} (ℛ : ResidualData 𝒟)

/-! ### The table `P` -/

/-- The table `P` at `(β, θ)` is the series of its row `pRow` on the residual window. -/
theorem eval_storedP (a : ℕ) (k : Fin 3) (β θ : ℝ) :
    (storedP ℛ.kernel a k).eval β θ = laurentEval (resIsCos k) 601 (tableRow ℛ a k β) θ := by
  rw [storedP, eval_resize (by norm_num) (by norm_num), eval_oddPTable]
  have hw : laurentEval (resIsCos k) (2 * 150 + 2 * 150 + 1) (tableRow ℛ a k β) θ =
      laurentEval (resIsCos k) (2 * 150) (pRowBase ℛ a k β) θ := by
    cases resIsCos k
    · simp only [laurentEval, Bool.cond_false, tableRow]
      exact laurentSin_widenRow (L := 150) (K := 150) _ θ
    · simp only [laurentEval, Bool.cond_true, tableRow]
      exact laurentCos_widenRow (L := 150) (K := 150) _ θ
  rw [show (601 : ℕ) = 2 * 150 + 2 * 150 + 1 from rfl, hw, pRowBase, laurentEval_rowCombination,
    sum_comm]
  refine sum_congr rfl fun l _ ↦ ?_
  rw [pCoefBeta, sum_mul, oddThetaMode_eq_laurentEval]

/-! ### Shape of the exact residual rows -/

/-- A difference of two symmetric Laurent rows is symmetric. -/
private theorem symm_sub {T : ℕ} {f g : ℕ → ℝ} (hf : IsLaurentSymm T f) (hg : IsLaurentSymm T g) :
    IsLaurentSymm T (fun i ↦ f i - g i) := fun i hi ↦ by
  simp only
  rw [hf i hi, hg i hi]

/-- A difference of two antisymmetric Laurent rows is antisymmetric. -/
private theorem anti_sub {T : ℕ} {f g : ℕ → ℝ} (hf : IsLaurentAnti T f) (hg : IsLaurentAnti T g) :
    IsLaurentAnti T (fun i ↦ f i - g i) := fun i hi ↦ by
  simp only
  rw [hf i hi, hg i hi]
  ring

/-- Widening a symmetric row on the window `300` keeps it symmetric. -/
private theorem widen150_symm {f : ℕ → ℝ} (h : IsLaurentSymm (2 * 150) f) :
    IsLaurentSymm (2 * 150 + 2 * 150 + 1) (widenRow 150 150 f) := by
  have := h.shift (2 * 150 + 1); rwa [← add_assoc] at this

/-- Widening an antisymmetric row on the window `300` keeps it antisymmetric. -/
private theorem widen150_anti {f : ℕ → ℝ} (h : IsLaurentAnti (2 * 150) f) :
    IsLaurentAnti (2 * 150 + 2 * 150 + 1) (widenRow 150 150 f) := by
  have := h.shift (2 * 150 + 1); rwa [← add_assoc] at this

/-- The row of the component `k` of the table has the shape and parity of the residual row `k`. -/
theorem pRow_shape (a : ℕ) (k : Fin 3) (β : ℝ) :
    LaurentShape (resIsCos k) (2 * 150 + 2 * 150 + 1) (tableRow ℛ a k β) ∧
      HasLaurentParity (kParity k) (tableRow ℛ a k β) := by
  have hpar := (hasLaurentParity_pRowBase ℛ a k β).shift (T := 2 * 150) (2 * 150 + 1)
  fin_cases k
  · exact ⟨widen150_symm
      (IsLaurentSymm.rowCombination (fun l ↦ isLaurentSymm_pressureLaurent l) _), hpar⟩
  · exact ⟨widen150_anti
      (IsLaurentAnti.rowCombination (fun l ↦ isLaurentAnti_profSwirlLaurent l) _), hpar⟩
  · exact ⟨widen150_anti
      (IsLaurentAnti.rowCombination (fun l ↦ isLaurentAnti_swirlLaurent l) _), hpar⟩

/-- **The shape of the exact residual rows**: symmetric for the radial row, antisymmetric for
the others, on the window `601`, with the frequencies of the parity `kParity k`. -/
theorem exactResRow_shape (a : ℕ) (k : Fin 3) (β : ℝ) :
    LaurentShape (resIsCos k) 601 (exactResRow ℛ a k β) ∧
      HasLaurentParity (kParity k) (exactResRow ℛ a k β) := by
  have hr := resRow_shape (𝒟.fieldN a) refinedCandidate k β
  have hp := pRow_shape ℛ a k β
  refine ⟨?_, ?_⟩
  · rw [show (601 : ℕ) = 2 * 150 + 2 * 150 + 1 from rfl]
    have h1 := hr.1
    have h2 := hp.1
    fin_cases k
    · exact symm_sub h1 h2
    · exact anti_sub h1 h2
    · exact anti_sub h1 h2
  · intro i hi
    by_cases h : resRow (𝒟.fieldN a) refinedCandidate k β i = 0
    · exact hp.2 i fun h' ↦ hi (by simp only [exactResRow, h, h', sub_self])
    · exact hr.2 i h

/-- The exact radial residual row is symmetric on the window `601`. -/
theorem isLaurentSymm_exactResRow_zero (a : ℕ) (β : ℝ) : IsLaurentSymm 601 (exactResRow ℛ a 0 β) :=
  (exactResRow_shape ℛ a 0 β).1

/-- The exact polar and azimuthal residual rows are antisymmetric on the window `601`. -/
theorem isLaurentAnti_exactResRow (a : ℕ) {k : Fin 3} (hk : k ≠ 0) (β : ℝ) :
    IsLaurentAnti 601 (exactResRow ℛ a k β) := by
  have h := (exactResRow_shape ℛ a k β).1
  fin_cases k
  · exact absurd rfl hk
  · exact h
  · exact h

/-- A Laurent slot of the parity of the row `k` on the window `601` lies in its compact row. -/
private theorem half_lt_rLen (k : Fin 3) {i : ℕ} (hi : i < 2 * 601 + 1) (h : i % 2 = kParity k) :
    i / 2 < rLen k := by
  fin_cases k <;> simp only [rLen, kParity] at h ⊢ <;> norm_num at h ⊢ <;> omega

/-- **The kernel rows in Laurent slots.** On the window `601` the exact residual row is the row
`resEx X G F k` of the kernel placed at the slots `2q + kParity k`, `q < rLen k`. -/
theorem exactResRow_eq_expandRow (a : ℕ) (β : ℝ) (k : Fin 3) {i : ℕ} (hi : i < 2 * 601 + 1) :
    exactResRow ℛ a k β i = expandRow (kParity k) (rLen k)
      (fun q ↦ resEx (resXEx ℛ a β k) (resGEx β) (resFEx ℛ a β) k q) i := by
  unfold expandRow
  by_cases h : i % 2 = kParity k
  · rw [ite_eq_left ⟨h, half_lt_rLen k hi h⟩]
    beta_reduce
    rw [resEx_eq_exactResRow, show 2 * (i / 2) + kParity k = i by omega]
  · rw [ite_eq_right fun h' ↦ h h'.1]
    by_contra hne
    exact h ((exactResRow_shape ℛ a k β).2 i hne)

/-! ### Evaluation -/

/-- **The residual less the subtracted table at a node.** At `β` with `sin β ≠ 0` the velocity
residual table of the field `a` at `refinedCandidate` less the subtracted table is the series of the
exact residual row on the window `601`. -/
theorem eval_velSubTrig_storedP (a : ℕ) {β : ℝ} (hβ : Real.sin β ≠ 0) (k : Fin 3) (θ : ℝ) :
    (velSubTrig refinedCandidate (𝒟.fieldN a) (storedP ℛ.kernel a) k).eval β θ =
      laurentEval (resIsCos k) 601 (exactResRow ℛ a k β) θ := by
  rw [velSubTrig, eval_sub, eval_velocityResidualTrig_eq (𝒟.fieldN a) refinedCandidate hβ k θ,
    eval_storedP, show (2 * 150 + 2 * 150 + 1 : ℕ) = 601 from rfl]
  unfold exactResRow
  rw [laurentEval_sub]

/-! ### The node `β = 0` -/

/-- At `β = 0` the velocity residual less the table vanishes. -/
theorem eval_velSubTrig_storedP_beta_zero (a : ℕ) (k : Fin 3) (θ : ℝ) :
    (velSubTrig refinedCandidate (𝒟.fieldN a) (storedP ℛ.kernel a) k).eval 0 θ = 0 := by
  have h := (velSubTrig_parity refinedCandidate (𝒟.fieldN a) (oddVelocityParity_storedP ℛ.kernel a)
    k).1 θ 0
  simp only [mul_zero, sub_zero, Bool.cond_false, neg_one_mul] at h
  linarith

/-- At `β = 0` the field-only series `0`, `3`, `8` and `9` vanish. -/
theorem fieldSeriesRow_beta_zero (a : ℕ) {p : ℕ} (hp : p = 0 ∨ p = 3 ∨ p = 8 ∨ p = 9) :
    fieldSeriesRow ℛ a 0 p = 0 := by
  rcases hp with rfl | rfl | rfl | rfl <;> funext i <;>
    simp [fieldSeriesRow, fieldF, fieldSwirlOnly, fieldSwirlLap, coefU, coefD1, coefD2, coefN,
      rowCombination, pRowBase, pCoefBeta, OddCoefficients.radialRowOf,
      OddCoefficients.polarRowOf, OddCoefficients.swirlRowOf, oddModeOf, cosModeDeriv]

/-- At `β = 0` the exact residual rows vanish. -/
theorem exactResRow_beta_zero (a : ℕ) (k : Fin 3) (i : ℕ) : exactResRow ℛ a k 0 i = 0 := by
  have F := fun p hp ↦ fieldSeriesRow_beta_zero ℛ a (p := p) hp
  have G := fun g (hg : g < 14) ↦ comboRowEx_beta_zero hg
  fin_cases k
  · change (exactResRow ℛ) a 0 0 i = 0
    rw [exactResRow_zero_eq]
    simp only [F 0 (by norm_num), G 0 (by norm_num), G 1 (by norm_num), G 2 (by norm_num),
      G 3 (by norm_num), G 4 (by norm_num), laurentConv_zero_right, widenRow,
      laurentShift_zero_fun, Pi.zero_apply, add_zero]
  · change (exactResRow ℛ) a 1 0 i = 0
    rw [exactResRow_one_eq]
    simp only [F 3 (by norm_num), G 0 (by norm_num), G 5 (by norm_num), G 6 (by norm_num),
      G 7 (by norm_num), G 8 (by norm_num), G 9 (by norm_num), laurentConv_zero_right, widenRow,
      laurentShift_zero_fun, Pi.zero_apply, add_zero]
  · change (exactResRow ℛ) a 2 0 i = 0
    rw [exactResRow_two_eq]
    simp only [F 8 (by norm_num), F 9 (by norm_num), G 0 (by norm_num), G 5 (by norm_num),
      G 10 (by norm_num), G 11 (by norm_num), G 12 (by norm_num), G 13 (by norm_num),
      laurentConv_zero_right, widenRow, laurentShift_zero_fun, Pi.zero_apply, add_zero]

/-- **The residual less the subtracted table on the `β` nodes.** At every node `β_j = jπ/3612`,
`j ≤ 1806`, the velocity residual table less the subtracted table is the series of the exact
residual row (both vanish at `j = 0`). -/
theorem eval_velSubTrig_storedP_node (a : ℕ) {j : ℕ} (hj : j ≤ 1806) (k : Fin 3) (θ : ℝ) :
    (velSubTrig refinedCandidate (𝒟.fieldN a) (storedP ℛ.kernel a) k).eval (resBeta j) θ =
      laurentEval (resIsCos k) 601 (exactResRow ℛ a k (resBeta j)) θ := by
  by_cases h0 : j = 0
  · subst h0
    have e : resBeta 0 = 0 := by simp [resBeta]
    rw [e, eval_velSubTrig_storedP_beta_zero,
      laurentEval_congr (g := fun _ ↦ 0) (fun i _ ↦ exactResRow_beta_zero ℛ a k i) θ]
    cases resIsCos k <;> simp [laurentEval, laurentCos, laurentSin]
  · refine eval_velSubTrig_storedP ℛ a ?_ k θ
    have hpos : (0 : ℝ) < j := by exact_mod_cast Nat.pos_of_ne_zero h0
    have hle : (j : ℝ) ≤ 1806 := by exact_mod_cast hj
    refine (Real.sin_pos_of_pos_of_lt_pi (by unfold resBeta; positivity) ?_).ne'
    unfold resBeta
    rw [div_lt_iff₀ (by norm_num)]
    nlinarith [Real.pi_pos]

/-! ### The reduced pressure gradients -/

/-- The widened field-only rows `14 + k` are the reduced pressure rows at the odd slots. -/
theorem expandRow_reducedRow (a : ℕ) (β : ℝ) {k : ℕ} (hk : k < 2) {i : ℕ} (hi : i < 601) :
    expandRow 1 300 (fun t ↦ resFEx ℛ a β (14 + k) t) i = fieldSeriesRow ℛ a β (14 + k) i := by
  have hpar := hasLaurentParity_fieldSeriesRow ℛ a β (p := 14 + k) (by omega)
  have h1 : fieldSeriesPar (14 + k) = 1 := by unfold fieldSeriesPar; rw [ite_eq_right (by omega)]
  unfold expandRow
  by_cases h : i % 2 = 1
  · rw [ite_eq_left ⟨h, by omega⟩]
    beta_reduce
    rw [resFEx, seriesEx_eq_fieldSeriesRow ℛ a β _ (by omega), h1,
      show 2 * (i / 2) + 1 = i by omega]
  · rw [ite_eq_right fun h' ↦ h h'.1]
    by_contra hne
    exact h (h1 ▸ hpar i (Ne.symm hne))

/-- **The radial reduced pressure gradient** at `(β, θ)` is the cosine series on the window `300`
of the field series `14` of the kernel at the odd slots. -/
theorem eval_reducedPressureGradientTrig_zero_expandRow (a : ℕ) (β θ : ℝ) :
    ((𝒟.fieldN a).reducedPressureGradientTrig 0).eval β θ =
      laurentCos 300 (expandRow 1 300 (fun t ↦ resFEx ℛ a β 14 t)) θ := by
  rw [eval_reducedPressureGradientTrig_zero, show (2 * 150 : ℕ) = 300 from rfl]
  exact Laurent.laurentCos_congr (fun i hi ↦ (expandRow_reducedRow ℛ a β (k := 0) (by norm_num)
    (by omega)).symm) θ

/-- **The polar reduced pressure gradient** at `(β, θ)` is the sine series on the window `300`
of the field series `15` of the kernel at the odd slots. -/
theorem eval_reducedPressureGradientTrig_one_expandRow (a : ℕ) (β θ : ℝ) :
    ((𝒟.fieldN a).reducedPressureGradientTrig 1).eval β θ =
      laurentSin 300 (expandRow 1 300 (fun t ↦ resFEx ℛ a β 15 t)) θ := by
  rw [eval_reducedPressureGradientTrig_one, show (2 * 150 : ℕ) = 300 from rfl]
  exact laurentSin_congr (fun i hi ↦ (expandRow_reducedRow ℛ a β (k := 1) (by norm_num)
    (by omega)).symm) θ

/-- The azimuthal reduced pressure gradient vanishes. -/
theorem eval_reducedPressureGradientTrig_two_fieldN (𝒟 : TableFamily) (a : ℕ) (β θ : ℝ) :
    ((𝒟.fieldN a).reducedPressureGradientTrig 2).eval β θ = 0 := by
  simp [OddCoefficients.reducedPressureGradientTrig]

/-- The radial reduced pressure row is symmetric on the window `300`. -/
theorem isLaurentSymm_expandRow_pressure (a : ℕ) (β : ℝ) :
    IsLaurentSymm 300 (expandRow 1 300 (fun t ↦ resFEx ℛ a β 14 t)) := fun i hi ↦ by
  have h := (reducedRow0_shape (𝒟.fieldN a) β).1 i hi
  rw [expandRow_reducedRow ℛ a β (k := 0) (by norm_num) (by omega),
    expandRow_reducedRow ℛ a β (k := 0) (by norm_num) hi]
  exact h

/-- The polar reduced pressure row is antisymmetric on the window `300`. -/
theorem isLaurentAnti_expandRow_pressure (a : ℕ) (β : ℝ) :
    IsLaurentAnti 300 (expandRow 1 300 (fun t ↦ resFEx ℛ a β 15 t)) := fun i hi ↦ by
  have h := (reducedRow1_shape (𝒟.fieldN a) β).1 i hi
  rw [expandRow_reducedRow ℛ a β (k := 1) (by norm_num) (by omega),
    expandRow_reducedRow ℛ a β (k := 1) (by norm_num) hi]
  exact h

end NavierStokes.Nonuniqueness.Shifted
