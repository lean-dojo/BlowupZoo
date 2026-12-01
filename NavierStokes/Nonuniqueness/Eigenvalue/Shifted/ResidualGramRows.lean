/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.Determinant.ResidualGramRows
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.ResidualGramAssembly
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.ResidualExactEval
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.ResidualNodeRowErrors

/-!
# The node errors of the decoded rows of a family from their `ℓ¹` row errors

For the data rows `ℛ : ResidualData 𝒟` of a family, as in
`NavierStokes.Nonuniqueness.Determinant.ResidualGramRows`: the node values of a field less its table
are the Laurent series of the exact residual row, the decoded values those of the decoded row, so
the difference at any `θ` is at most the `ℓ¹` distance of the compact rows, and the other parity of
the decoded row is at most the same (`abs_kernelXA_le`); the same holds for the reduced pressure
rows (`abs_kernelYA_le`).
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.Shifted

open Determinant
open PDE.Analysis Finset ResidualRows FiniteRank FiniteRank.OddCoefficients

variable {𝒟 : TableFamily} (ℛ : ResidualData 𝒟)

/-- **The velocity node errors from the row error.** -/
theorem abs_kernelXA_le {a : ℕ} {i : Fin 1807} {k : Fin 3} {E : ℝ}
    (hE : ∑ t ∈ range (rLen k), |(nodeXi (stAt ℛ i) (pstAt i) i a k t : ℝ) / 2 ^ 48 -
      resEx (resXEx ℛ a (resBeta i) k) (resGEx (resBeta i)) (resFEx ℛ a (resBeta i)) k t| ≤ E)
    (n : Fin 613) :
    |exactX 𝒟 (fun a ↦ storedP ℛ.kernel a) a n i k - kernelXA ℛ a n i k| ≤ E ∧
      |kernelZA ℛ a n i k| ≤ E :=
        by
  set β := resBeta i
  set ER := exactResRow ℛ a k β
  set KR := nodeVelRow ℛ i a k
  have hl1 : ∑ i' ∈ range (2 * 601 + 1), |ER i' - KR i'| ≤ E := by
    have e : ∀ i' ∈ range (2 * 601 + 1), ER i' - KR i' =
        expandRow (kParity k) (rLen k) (fun t ↦
          resEx (resXEx ℛ a β k) (resGEx β) (resFEx ℛ a β) k t -
            (nodeXi (stAt ℛ i) (pstAt i) i a k t : ℝ) / 2 ^ 48) i' := by
      intro i' hi'
      change (exactResRow ℛ) a k β i' - nodeVelRow ℛ i a k i' = _
      rw [exactResRow_eq_expandRow ℛ a β k (mem_range.mp hi')]
      exact expandRow_sub _ _ _ _ i'
    rw [sum_congr rfl fun i' hi' ↦ by rw [e i' hi'],
      sum_abs_expandRow (kParity_lt k) (rLen_kParity k) (rLen_le k).2]
    refine le_trans (le_of_eq (sum_congr rfl fun t _ ↦ abs_sub_comm _ _)) hE
  have hX :
      exactX 𝒟 (fun a ↦ storedP ℛ.kernel a) a n i k = laurentEval (resIsCos k) 601 ER (thetaK n) :=
      by
    unfold exactX velNodeVal
    rw [betaNode_eq_resBeta]
    exact eval_velSubTrig_storedP_node ℛ a (Nat.lt_succ_iff.mp i.isLt) k _
  rw [hX]
  unfold kernelXA kernelX kernelZA kernelZ laurentEval resIsCos
  by_cases hk : (k : ℕ) = 0
  · have hk' : k = 0 := Fin.ext hk
    rw [ite_eq_left hk, ite_eq_left hk, show ((k : ℕ) == 0) = true by rw [hk]; rfl,
      Bool.cond_true]
    refine ⟨(abs_laurentCos_sub_le' 601 ER KR (thetaK n)).trans hl1, ?_⟩
    have h0 : laurentSin 601 ER (thetaK n) = 0 := by
      subst hk'; exact laurentSin_eq_zero_of_symm (isLaurentSymm_exactResRow_zero ℛ a β) _
    rw [show laurentSin 601 KR (thetaK n) = -(laurentSin 601 ER (thetaK n) -
      laurentSin 601 KR (thetaK n)) by rw [h0]; ring, abs_neg]
    exact (abs_laurentSin_sub_le' 601 ER KR (thetaK n)).trans hl1
  · have hk' : k ≠ 0 := fun h ↦ hk (by rw [h]; rfl)
    rw [ite_eq_right hk, ite_eq_right hk,
      show ((k : ℕ) == 0) = false by simpa using hk, Bool.cond_false]
    refine ⟨(abs_laurentSin_sub_le' 601 ER KR (thetaK n)).trans hl1, ?_⟩
    have h0 : laurentCos 601 ER (thetaK n) = 0 :=
      laurentCos_eq_zero_of_anti (isLaurentAnti_exactResRow ℛ a hk' β) _
    rw [show laurentCos 601 KR (thetaK n) = -(laurentCos 601 ER (thetaK n) -
      laurentCos 601 KR (thetaK n)) by rw [h0]; ring, abs_neg]
    exact (abs_laurentCos_sub_le' 601 ER KR (thetaK n)).trans hl1

/-- **The pressure node errors from the row errors.** -/
theorem abs_kernelYA_le {a : ℕ} {i : Fin 1807} {E : ℝ}
    (hE : ∀ k < 2, ∑ t ∈ range 300, |(nodeY (stAt ℛ i) i a k t : ℝ) / 2 ^ 48 -
      resFEx ℛ a (resBeta i) (14 + k) t| ≤ E) (n : Fin 613) (k : Fin 3) :
    |exactY 𝒟 a n i k - kernelYA ℛ a n i k| ≤ E ∧ |kernelZyA ℛ a n i k| ≤ E := by
  set β := resBeta i
  have hE0 : 0 ≤ E := le_trans (sum_nonneg fun _ _ ↦ abs_nonneg _) (hE 0 (by norm_num))
  have hl1 : ∀ k' < 2, ∑ i' ∈ range (2 * 300 + 1),
      |expandRow 1 300 (fun t ↦ resFEx ℛ a β (14 + k') t) i' - nodePressRow ℛ i a k' i'| ≤ E := by
    intro k' hk'
    have e : ∀ i', expandRow 1 300
        (fun t ↦ resFEx ℛ a β (14 + k') t) i' - nodePressRow ℛ i a k' i' =
        expandRow 1 300 (fun t ↦ resFEx ℛ a β (14 + k') t -
          (nodeY (stAt ℛ i) i a k' t : ℝ) / 2 ^ 48) i' := fun i' ↦ expandRow_sub _ _ _ _ i'
    rw [sum_congr rfl fun i' _ ↦ by rw [e i'],
      sum_abs_expandRow (by norm_num) (by norm_num) (by norm_num)]
    exact le_trans (le_of_eq (sum_congr rfl fun t _ ↦ abs_sub_comm _ _)) (hE k' hk')
  have hY : ∀ k : Fin 3, exactY 𝒟 a n i k =
      ((𝒟.fieldN a).reducedPressureGradientTrig k).eval β (thetaK n) := by
    intro k
    unfold exactY pressNodeVal
    rw [betaNode_eq_resBeta]
  rw [hY]
  unfold kernelYA kernelY kernelZyA kernelZy
  fin_cases k
  · simp only [Fin.zero_eta, Fin.isValue, ite_true]
    rw [eval_reducedPressureGradientTrig_zero_expandRow]
    refine ⟨(abs_laurentCos_sub_le' 300 _ _ _).trans (hl1 0 (by norm_num)), ?_⟩
    have h0 : laurentSin 300 (expandRow 1 300 (fun t ↦ resFEx ℛ a β 14 t)) (thetaK n) = 0 :=
      laurentSin_eq_zero_of_symm (isLaurentSymm_expandRow_pressure ℛ a β) _
    rw [show laurentSin 300 (nodePressRow ℛ i a 0) (thetaK n) =
      -(laurentSin 300 (expandRow 1 300 (fun t ↦ resFEx ℛ a β 14 t)) (thetaK n) -
        laurentSin 300 (nodePressRow ℛ i a 0) (thetaK n)) by rw [h0]; ring, abs_neg]
    exact (abs_laurentSin_sub_le' 300 _ _ _).trans (hl1 0 (by norm_num))
  · simp only [Fin.mk_one, Fin.isValue, one_ne_zero, ite_false, ite_true]
    rw [eval_reducedPressureGradientTrig_one_expandRow]
    refine ⟨(abs_laurentSin_sub_le' 300 _ _ _).trans (hl1 1 (by norm_num)), ?_⟩
    have h0 : laurentCos 300 (expandRow 1 300 (fun t ↦ resFEx ℛ a β 15 t)) (thetaK n) = 0 :=
      laurentCos_eq_zero_of_anti (isLaurentAnti_expandRow_pressure ℛ a β) _
    rw [show laurentCos 300 (nodePressRow ℛ i a 1) (thetaK n) =
      -(laurentCos 300 (expandRow 1 300 (fun t ↦ resFEx ℛ a β 15 t)) (thetaK n) -
        laurentCos 300 (nodePressRow ℛ i a 1) (thetaK n)) by rw [h0]; ring, abs_neg]
    exact (abs_laurentCos_sub_le' 300 _ _ _).trans (hl1 1 (by norm_num))
  · simp only [Fin.reduceFinMk, Fin.isValue, OfNat.ofNat_ne_zero, ite_false,
      OfNat.ofNat_ne_one]
    rw [eval_reducedPressureGradientTrig_two_fieldN]
    simp [hE0]

end NavierStokes.Nonuniqueness.Shifted
