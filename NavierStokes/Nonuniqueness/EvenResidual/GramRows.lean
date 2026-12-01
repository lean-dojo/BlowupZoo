/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.EvenResidual.ExactProducts
public import NavierStokes.Nonuniqueness.EvenResidual.SplitNodes
public import NavierStokes.Nonuniqueness.EvenResidual.NodeTheta
public import NavierStokes.Nonuniqueness.Determinant.ResidualGramRows

/-!
# The node errors of the decoded even rows from their `ℓ¹` row errors

The node values of an even paper field less its table (the negated intermediate table) are the
Laurent series of the exact even residual row (`evExactX_eq`), the decoded values those of the
decoded row, both rows in the compact layout `expandRow` (`evExactRow_eq_expandRow`); so the
difference at any `θ` is at most the `ℓ¹` distance of the compact rows, and the other parity of
the decoded row is at most the same, the exact row having none (`abs_evKernelXA_le`). The same
holds for the reduced pressure rows (`abs_evKernelYA_le`).
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.EvenResidual

open PDE.Analysis PDE.Analysis.TrigPoly2 Finset NavierStokes.Nonuniqueness.Determinant
open NavierStokes.SpectralProfile
open NavierStokes.Nonuniqueness.FiniteRank (DecayingCoefficients intermediateTable)
open NavierStokes.Nonuniqueness.FiniteRank.OddCoefficients (laurentEval)

/-- The table subtracted from the even field `a`: the negated intermediate table. -/
def evPTab (a : ℕ) : Fin 3 → TrigPoly2 3006 601 ℝ :=
  fun k ↦ -(intermediateTable (interCoeffsN a) k).resize

/-- The exact velocity node values of the even paper field `a` less its table. -/
def evExactX (a : ℕ) : Fin 613 → Fin 1807 → Fin 3 → ℝ :=
  evVelNodeVal (paperEvenFieldN a) refinedCandidate (evPTab a) 1806 612

/-- The exact quotient pressure node values of the even paper field `a`. -/
def evExactY (a : ℕ) : Fin 613 → Fin 1807 → Fin 3 → ℝ :=
  evPressNodeVal (paperEvenFieldN a) 1806 612

/-- The negated intermediate table has the exact Laurent rows and component parities required for
the even paper-field residual, on the fixed radial/angular table dimensions. -/
theorem evPTab_rows (a : ℕ) :
    TableRows (N := 1200) (M := 300) (K := 150) (L := 150) (evPTab a) (evPRows a) :=
  tableRows_neg_intermediateTable (interCoeffsN a) (by norm_num)

/-- **The exact node values are the series of the exact even residual rows.** -/
theorem evExactX_eq (a : ℕ) (n : Fin 613) (i : Fin 1807) (k : Fin 3) :
    evExactX a n i k =
      laurentEval (evIsCos k) 601 (evExactRow a k (betaNode 1806 i)) (thetaK n) := by
  unfold evExactX evVelNodeVal evExactRow
  exact eval_fieldOperatorTrig_sub_eq (paperEvenFieldN a) refinedCandidate
    (by rw [paperEvenFieldN_scale]; norm_num) (evPTab_rows a) k _ _

/-- The analytic component-parity selector and the kernel compact-layout selector agree for all
three even components. -/
theorem evParity_eq (k : Fin 3) : evParity k = evKParity k := by
  unfold evParity evKParity; rfl

/-- The 601-centered Laurent window is exactly covered by each component compact length and parity:
601 odd-index slots or 602 even-index slots. -/
theorem evRLen_kParity (k : ℕ) : 2 * 601 = 2 * (evRLen k - 1) + 2 * evKParity k := by
  rcases evRLen_cases k with h | h <;> rw [h.2] <;> unfold evKParity
  · rw [ite_eq_left h.1]
  · rw [ite_eq_right h.1]

/-- The compact residual parity selector always chooses one of the two coefficient parities. -/
theorem evKParity_lt (k : ℕ) : evKParity k < 2 := by unfold evKParity; split_ifs <;> norm_num

/-- **The exact even residual row in the compact layout.** -/
theorem evExactRow_eq_expandRow {a : ℕ} (ha : a < 19) (β : ℝ) (k : Fin 3) {i : ℕ}
    (hi : i < 2 * 601 + 1) :
    evExactRow a k β i = expandRow (evKParity k) (evRLen k)
      (fun t ↦ evResEx (evResXEx a β k) (resGEx β) (evResFEx a β) k t) i := by
  have hpar := (evVelRow_shape (paperEvenFieldN a) refinedCandidate (evPTab_rows a) k β).2
  rw [evParity_eq] at hpar
  have hL := evRLen_kParity k
  have hr := evKParity_lt k
  unfold expandRow
  by_cases h : i % 2 = evKParity k ∧ i / 2 < evRLen k
  · rw [ite_eq_left h]
    dsimp only
    rw [evResEx_eq_evExactRow ha β (i / 2) k]
    congr 1
    omega
  · rw [ite_eq_right h]
    by_contra hne
    have := hpar i hne
    apply h
    refine ⟨this, ?_⟩
    have := evRLen_le k
    omega

/-- **The velocity node errors from the row error.** -/
theorem abs_evKernelXA_le {a : ℕ} (ha : a < 19) {i : Fin 1807} {k : Fin 3} {E : ℝ}
    (hE : ∑ t ∈ range (evRLen k), |(evNodeXi (evStAt i) (evPstAt i) i a k t : ℝ) / 2 ^ 48 -
      evResEx (evResXEx a (betaNode 1806 i) k) (resGEx (betaNode 1806 i))
        (evResFEx a (betaNode 1806 i)) k t| ≤ E)
    (n : Fin 613) :
    |evExactX a n i k - evKernelXA a n i k| ≤ E ∧ |evKernelZA a n i k| ≤ E := by
  set β := betaNode 1806 i
  set ER := evExactRow a k β
  set KR := evNodeVelRow i a k
  have hl1 : ∑ i' ∈ range (2 * 601 + 1), |ER i' - KR i'| ≤ E := by
    have e : ∀ i' ∈ range (2 * 601 + 1), ER i' - KR i' =
        expandRow (evKParity k) (evRLen k) (fun t ↦
          evResEx (evResXEx a β k) (resGEx β) (evResFEx a β) k t -
            (evNodeXi (evStAt i) (evPstAt i) i a k t : ℝ) / 2 ^ 48) i' := by
      intro i' hi'
      change evExactRow a k β i' - evNodeVelRow i a k i' = _
      rw [evExactRow_eq_expandRow ha β k (mem_range.mp hi')]
      exact expandRow_sub _ _ _ _ i'
    rw [sum_congr rfl fun i' hi' ↦ by rw [e i' hi'],
      sum_abs_expandRow (evKParity_lt k) (evRLen_kParity k) (evRLen_le k).2]
    exact le_trans (le_of_eq (sum_congr rfl fun t _ ↦ abs_sub_comm _ _)) hE
  have hshape := (evVelRow_shape (paperEvenFieldN a) refinedCandidate (evPTab_rows a) k β).1
  rw [evExactX_eq]
  unfold evKernelXA evKernelX evKernelZA evKernelZ laurentEval evIsCos
  by_cases hk : (k : ℕ) = 0
  · rw [ite_eq_left hk, ite_eq_left hk, show ((k : ℕ) == 0) = true by rw [hk]; rfl,
      Bool.cond_true]
    have hs : IsLaurentSymm 601 ER := by
      have := hshape
      unfold FiniteRank.LaurentShape evIsCos at this
      rw [show ((k : ℕ) == 0) = true by rw [hk]; rfl, Bool.cond_true] at this
      exact this
    refine ⟨(abs_laurentCos_sub_le' 601 ER KR (thetaK n)).trans hl1, ?_⟩
    have h0 : laurentSin 601 ER (thetaK n) = 0 := laurentSin_eq_zero_of_symm hs _
    rw [show laurentSin 601 KR (thetaK n) = -(laurentSin 601 ER (thetaK n) -
      laurentSin 601 KR (thetaK n)) by rw [h0]; ring, abs_neg]
    exact (abs_laurentSin_sub_le' 601 ER KR (thetaK n)).trans hl1
  · rw [ite_eq_right hk, ite_eq_right hk,
      show ((k : ℕ) == 0) = false by simpa using hk, Bool.cond_false]
    have hs : IsLaurentAnti 601 ER := by
      have := hshape
      unfold FiniteRank.LaurentShape evIsCos at this
      rw [show ((k : ℕ) == 0) = false by simpa using hk, Bool.cond_false] at this
      exact this
    refine ⟨(abs_laurentSin_sub_le' 601 ER KR (thetaK n)).trans hl1, ?_⟩
    have h0 : laurentCos 601 ER (thetaK n) = 0 := laurentCos_eq_zero_of_anti hs _
    rw [show laurentCos 601 KR (thetaK n) = -(laurentCos 601 ER (thetaK n) -
      laurentCos 601 KR (thetaK n)) by rw [h0]; ring, abs_neg]
    exact (abs_laurentCos_sub_le' 601 ER KR (thetaK n)).trans hl1

/-- The exact reduced pressure row `k < 2` in the compact layout. -/
theorem evPressRow_eq_expandRow {a : ℕ} (ha : a < 19) (β : ℝ) {k : ℕ} (hk : k < 2) {i : ℕ}
    (hi : i < 2 * 300 + 1) :
    evSeriesRow a β (14 + k) i = expandRow 0 301 (fun t ↦ evResFEx a β (14 + k) t) i := by
  have hpar := hasLaurentParity_evSeriesRow a β (p := 14 + k) (by omega)
  have hp0 : evSeriesPar (14 + k) = 0 := by unfold evSeriesPar; rw [ite_eq_right (by omega)]
  rw [hp0] at hpar
  unfold expandRow evResFEx
  by_cases h : i % 2 = 0 ∧ i / 2 < 301
  · rw [ite_eq_left h]
    dsimp only
    rw [evSeriesEx_eq_evSeriesRow ha β (i / 2) (show 14 + k < 16 by omega), hp0]
    congr 1
    omega
  · rw [ite_eq_right h]
    by_contra hne
    exact h ⟨hpar i hne, by omega⟩

/-- **The pressure node errors from the row errors.** -/
theorem abs_evKernelYA_le {a : ℕ} (ha : a < 19) {i : Fin 1807} {E : ℝ}
    (hE : ∀ k < 2, ∑ t ∈ range 301, |(evNodeY (evStAt i) i a k t : ℝ) / 2 ^ 48 -
      evResFEx a (betaNode 1806 i) (14 + k) t| ≤ E) (n : Fin 613) (k : Fin 3) :
    |evExactY a n i k - evKernelYA a n i k| ≤ E ∧ |evKernelZyA a n i k| ≤ E := by
  set β := betaNode 1806 i
  set B := paperEvenFieldN a
  have hE0 : 0 ≤ E := le_trans (sum_nonneg fun _ _ ↦ abs_nonneg _) (hE 0 (by norm_num))
  have hl1 : ∀ k' < 2, ∑ i' ∈ range (2 * 300 + 1),
      |evSeriesRow a β (14 + k') i' - evNodePressRow i a k' i'| ≤ E := by
    intro k' hk'
    have e : ∀ i' ∈ range (2 * 300 + 1), evSeriesRow a β (14 + k') i' - evNodePressRow i a k' i' =
        expandRow 0 301 (fun t ↦ evResFEx a β (14 + k') t -
          (evNodeY (evStAt i) i a k' t : ℝ) / 2 ^ 48) i' := fun i' hi' ↦ by
      rw [evPressRow_eq_expandRow ha β hk' (mem_range.mp hi')]
      exact expandRow_sub _ _ _ _ i'
    rw [sum_congr rfl fun i' hi' ↦ by rw [e i' hi'],
      sum_abs_expandRow (by norm_num) (by norm_num) (by norm_num)]
    exact le_trans (le_of_eq (sum_congr rfl fun t _ ↦ abs_sub_comm _ _)) (hE k' hk')
  unfold evExactY evPressNodeVal evKernelYA evKernelY evKernelZyA evKernelZy
  fin_cases k
  · simp only [Fin.zero_eta, Fin.isValue, ite_true]
    rw [eval_fieldPressureQuotientTrig_zero_eq B (le_refl _) (le_refl _)]
    have h14 := hl1 0 (by norm_num)
    simp only [add_zero] at h14
    change |laurentCos 300 (evSeriesRow a β 14) (thetaK n) -
      laurentCos 300 (evNodePressRow i a 0) (thetaK n)| ≤ E ∧ _
    refine ⟨(abs_laurentCos_sub_le' 300 _ _ _).trans h14, ?_⟩
    have h0 : laurentSin 300 (evSeriesRow a β 14) (thetaK n) = 0 :=
      laurentSin_eq_zero_of_symm (evPressRow0_shape B β).1 _
    rw [show laurentSin 300 (evNodePressRow i a 0) (thetaK n) =
      -(laurentSin 300 (evSeriesRow a β 14) (thetaK n) -
        laurentSin 300 (evNodePressRow i a 0) (thetaK n)) by rw [h0]; ring, abs_neg]
    exact (abs_laurentSin_sub_le' 300 _ _ _).trans h14
  · simp only [Fin.mk_one, Fin.isValue, one_ne_zero, ite_false, ite_true]
    rw [eval_fieldPressureQuotientTrig_one_eq B (by norm_num) (le_refl _)]
    have h15 := hl1 1 (by norm_num)
    change |laurentSin 300 (evSeriesRow a β 15) (thetaK n) -
      laurentSin 300 (evNodePressRow i a 1) (thetaK n)| ≤ E ∧ _
    refine ⟨(abs_laurentSin_sub_le' 300 _ _ _).trans h15, ?_⟩
    have h0 : laurentCos 300 (evSeriesRow a β 15) (thetaK n) = 0 :=
      laurentCos_eq_zero_of_anti (evPressRow1_shape B β).1 _
    rw [show laurentCos 300 (evNodePressRow i a 1) (thetaK n) =
      -(laurentCos 300 (evSeriesRow a β 15) (thetaK n) -
        laurentCos 300 (evNodePressRow i a 1) (thetaK n)) by rw [h0]; ring, abs_neg]
    exact (abs_laurentCos_sub_le' 300 _ _ _).trans h15
  · simp only [Fin.reduceFinMk, Fin.isValue, OfNat.ofNat_ne_zero, ite_false,
      OfNat.ofNat_ne_one]
    rw [eval_fieldPressureQuotientTrig_two]
    simp [hE0]

end NavierStokes.Nonuniqueness.EvenResidual
