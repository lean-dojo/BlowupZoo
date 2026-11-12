/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Framework.Planar.MixedDerivBridge
import Mathlib.Analysis.Calculus.TangentCone.Prod

import AffineCore.Design.Statement.Planar
import AffineCore.Design.Statement.Schedule
import AffineCore.Design.Statement.TwoScale
import AffineCore.Cascade.Framework.Planar.SlabCalculus
import AffineCore.Assembly.Construction.OwnedForces
import AffineCore.Cascade.Proofs.Planar.SubstPressure
import AffineCore.Cascade.Proofs.Planar.SubstNormBounds
import AffineCore.Cascade.Proofs.Planar.Lem31F
import AffineCore.Cascade.Proofs.Planar.Lem34
public import AffineCore.Assembly.Statement.Assembled

/-!
# Helpers for parts (b) and (c) of Theorem 7.2

Helpers of the manuscript's Theorem 7.2 (`ForceNormBoundsStatement.proof` and
`ForcesAdmissibleStatement.proof`), which turns the assembled fields into a solution with a smooth
force.

Part (b) bounds the space-time `C^k` norm of an assembled field `F = F_b + Σ_m G_m` by that of the
base plus the sum of the layer norms (`cnormST_total_le`). The layers whose order `k_m` is
below `k` are finitely many and each has finite norm (`tsum_head_lt_top`), and the others are
bounded by `N_m^(-1/2)`, which is summable because the frequencies grow at least geometrically
(`thm_7_2_b_summable_N_rpow`, `tsum_N_rpow_lt_top`). Curls cost one derivative
(`thm_7_2_b_cnormST_curl_le`).

Part (c) extends a smooth odd force with compact support, curl `E` and mean-zero `E` from `[0, T)`
to the closed slab `[0, T]` with the same properties (`exists_closedSlab_extension`, from Lemma
3.4), and compares the `X_q` norm with the space-time `C^q` norm (`XqNormST_le`).
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology InnerProductSpace
open scoped ContDiff ENNReal NNReal

namespace AffineCore.Construction.Assembly.ForceNorms

open BoussinesqBlowup Planar PDE

/-- For an admissible design every tower exponent `Q_m` is at least `2`. -/
private theorem thm_7_2_b_two_le_Q (P : DesignParams) (hP : P.Admissible) (m : ℕ) : 2 ≤ Q P m := by
  unfold Q
  have := hP.q0_large
  omega

/-- For `N_1 ≥ 1` every frequency `N_m` with `m ≥ 1` is at least `N_1` and at least `1`. -/
private theorem thm_7_2_b_N_ge {P : DesignParams} (hP : P.Admissible) {N1 : ℝ} (hN1 : 1 ≤ N1) :
    ∀ m, 1 ≤ m → N1 ≤ N P N1 m ∧ 1 ≤ N P N1 m := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base => simp [N, hN1]
  | succ n hn ih =>
      obtain ⟨ih1, ih2⟩ := ih
      match n, hn with
      | (n' + 1), _ =>
        have hQ : 2 ≤ Q P (n' + 2) := thm_7_2_b_two_le_Q P hP _
        have hpow : N P N1 (n' + 1) ≤ N P N1 (n' + 1) ^ Q P (n' + 2) := by
          calc N P N1 (n' + 1) = N P N1 (n' + 1) ^ 1 := (pow_one _).symm
            _ ≤ _ := pow_le_pow_right₀ ih2 (by omega)
        refine ⟨?_, ?_⟩
        · change N1 ≤ N P N1 (n' + 1) ^ Q P (n' + 2)
          exact le_trans ih1 hpow
        · change 1 ≤ N P N1 (n' + 1) ^ Q P (n' + 2)
          exact le_trans ih2 hpow

/-- Each frequency is at least the square of the previous one: `N_m² ≤ N_{m+1}`. -/
private theorem thm_7_2_b_N_succ_ge_sq {P : DesignParams} (hP : P.Admissible)
    {N1 : ℝ} (hN1 : 1 ≤ N1)
    {m : ℕ} (hm : 1 ≤ m) :
    N P N1 m ^ 2 ≤ N P N1 (m + 1) := by
  match m, hm with
  | (n + 1), _ =>
    change N P N1 (n + 1) ^ 2 ≤ N P N1 (n + 1) ^ Q P (n + 2)
    exact pow_le_pow_right₀ (thm_7_2_b_N_ge hP hN1 (n + 1) (by omega)).2 (thm_7_2_b_two_le_Q P hP _)

/-- `N_m^(-1/2) ≤ (N_1^(-1/2))^m` for `m ≥ 1`. -/
private theorem thm_7_2_b_N_rpow_le {P : DesignParams} (hP : P.Admissible) {N1 : ℝ} (hN1 : 1 ≤ N1) :
    ∀ m, 1 ≤ m →
      N P N1 m ^ (-(1 / 2 : ℝ)) ≤ (N1 ^ (-(1 / 2 : ℝ))) ^ m := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base => simp [N]
  | succ n hn ih =>
      have hNn := (thm_7_2_b_N_ge hP hN1 n hn)
      have hsq := thm_7_2_b_N_succ_ge_sq hP hN1 hn
      have h1 : N P N1 (n + 1) ^ (-(1 / 2 : ℝ)) ≤ (N P N1 n ^ 2) ^ (-(1 / 2 : ℝ)) := by
        apply Real.rpow_le_rpow_of_nonpos (pow_pos (by linarith [hNn.2]) 2) hsq (by norm_num)
      have h2 : (N P N1 n ^ 2) ^ (-(1 / 2 : ℝ)) =
          N P N1 n ^ (-(1 / 2 : ℝ)) * N P N1 n ^ (-(1 / 2 : ℝ)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith [hNn.2]),
            ← Real.rpow_add (by linarith [hNn.2])]
        norm_num
      have h3 : N P N1 n ^ (-(1 / 2 : ℝ)) ≤ N1 ^ (-(1 / 2 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos (by linarith) hNn.1 (by norm_num)
      calc N P N1 (n + 1) ^ (-(1 / 2 : ℝ))
          ≤ N P N1 n ^ (-(1 / 2 : ℝ)) * N P N1 n ^ (-(1 / 2 : ℝ)) := by linarith
        _ ≤ (N1 ^ (-(1 / 2 : ℝ))) ^ n * N1 ^ (-(1 / 2 : ℝ)) := by
            apply mul_le_mul ih h3 (Real.rpow_nonneg (by linarith [hNn.2]) _)
              (pow_nonneg (Real.rpow_nonneg (by linarith) _) _)
        _ = (N1 ^ (-(1 / 2 : ℝ))) ^ (n + 1) := by ring

/-- For `N_1 > 1` the series `Σ_{m ≥ 1} N_m^(-1/2)` converges. -/
private theorem thm_7_2_b_summable_N_rpow {P : DesignParams} (hP : P.Admissible) {N1 : ℝ}
    (hN1 : 1 < N1) :
    Summable (fun m : ℕ ↦ if 1 ≤ m then N P N1 m ^ (-(1 / 2 : ℝ)) else 0) := by
  have hr0 : 0 ≤ N1 ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg (by linarith) _
  have hr1 : N1 ^ (-(1 / 2 : ℝ)) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg hN1 (by norm_num)
  refine Summable.of_nonneg_of_le (fun m ↦ ?_) (fun m ↦ ?_) (summable_geometric_of_lt_one hr0 hr1)
  · by_cases hm : 1 ≤ m
    · simp only [hm, ite_true]
      exact Real.rpow_nonneg (by linarith [(thm_7_2_b_N_ge hP hN1.le m hm).2]) _
    · simp [hm]
  · by_cases hm : 1 ≤ m
    · simp only [hm, ite_true]; exact thm_7_2_b_N_rpow_le hP hN1.le m hm
    · simp only [hm, ite_false]; positivity

/-- For valid windows `C_Σ > 3/2`. -/
private theorem thm_7_2_b_CSig_gt {W : LemmaSWindows} (hW : W.Valid) : 3 / 2 < W.CSig := by
  have hz : 3 / 2 < W.zetaHi := hW.zetaHi_gt
  have hG : 0 < W.Ghi := by linarith [hW.Ghi_gt, hW.vbar_gt]
  have he : 1 < Real.exp W.Ghi := Real.one_lt_exp_iff.mpr hG
  unfold LemmaSWindows.CSig
  nlinarith

/-- The nesting condition forces `N_1 > 1`. -/
theorem one_lt_N1_of_nestingLarge {W : LemmaSWindows} (hW : W.Valid) {P : DesignParams} {N1 : ℝ}
    (hN : TwoScale.NestingLarge W P N1) : 1 < N1 := by
  obtain ⟨h1, -, -, h4⟩ := hN
  rcases lt_or_eq_of_le h1 with h | h
  · exact h
  · subst h
    rw [Real.one_rpow, Real.one_rpow, mul_one] at h4
    linarith [thm_7_2_b_CSig_gt hW]

/-- Splitting a sum over the layers at the threshold `k'`: the layers with `k_m < k'` and the rest,
the latter bounded termwise by `tail`. -/
private theorem thm_7_2_b_split_tsum {c tail : ℕ → ℝ≥0∞} {kseq : ℕ → ℕ} (k' : ℕ)
    (hsmall : ∀ m : ℕ, 1 ≤ m → k' ≤ kseq m → c m ≤ tail m) :
    (∑' m : ℕ, if 1 ≤ m then c m else 0) ≤
      (∑' m : ℕ, if 1 ≤ m ∧ kseq m < k' then c m else 0) +
        ∑' m : ℕ, if 1 ≤ m then tail m else 0 := by
  rw [← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun m ↦ ?_
  by_cases hm : 1 ≤ m
  · by_cases hk : kseq m < k'
    · simp only [hm, hk, and_self, ite_true]
      exact le_self_add
    · simp only [hm, hk, and_false, ite_true, ite_false, zero_add]
      exact hsmall m hm (not_lt.mp hk)
  · simp [hm]

/-- If `k_m → ∞`, only finitely many layers have `k_m < k'`, so their part of the sum is finite when
each term is. -/
theorem tsum_head_lt_top {c : ℕ → ℝ≥0∞} {kseq : ℕ → ℕ} (hk : Tendsto kseq atTop atTop)
    (k' : ℕ) (hc : ∀ m : ℕ, 1 ≤ m → c m < ⊤) :
    (∑' m : ℕ, if 1 ≤ m ∧ kseq m < k' then c m else 0) < ⊤ := by
  obtain ⟨M, hM⟩ := Filter.tendsto_atTop_atTop.mp hk k'
  have hzero : ∀ m ∉ Finset.range M, (if 1 ≤ m ∧ kseq m < k' then c m else 0) = 0 := by grind
  rw [tsum_eq_sum hzero]
  refine ENNReal.sum_lt_top.mpr fun m _ ↦ ?_
  by_cases h : 1 ≤ m ∧ kseq m < k'
  · rw [ite_eq_left h]; exact hc m h.1
  · rw [ite_eq_right h]; exact ENNReal.zero_lt_top

/-- `Σ_{m ≥ 1} N_m^(-1/2)` is finite as an extended real. -/
theorem tsum_N_rpow_lt_top {P : DesignParams} (hP : P.Admissible) {N1 : ℝ} (hN1 : 1 < N1) :
    (∑' m : ℕ, if 1 ≤ m then ENNReal.ofReal (N P N1 m ^ (-(1 / 2 : ℝ))) else 0) < ⊤ := by
  have hs := thm_7_2_b_summable_N_rpow hP hN1
  have hnn : ∀ m : ℕ, 0 ≤ (if 1 ≤ m then N P N1 m ^ (-(1 / 2 : ℝ)) else 0) := by
    intro m
    by_cases hm : 1 ≤ m
    · simp only [hm, ite_true]
      exact Real.rpow_nonneg (by linarith [(thm_7_2_b_N_ge hP hN1.le m hm).2]) _
    · simp [hm]
  have heq : (∑' m : ℕ, if 1 ≤ m then ENNReal.ofReal (N P N1 m ^ (-(1 / 2 : ℝ))) else 0)
      = ∑' m : ℕ, ENNReal.ofReal (if 1 ≤ m then N P N1 m ^ (-(1 / 2 : ℝ)) else 0) := by
    congr 1; funext m; by_cases hm : 1 ≤ m <;> simp [hm]
  rw [heq, ← ENNReal.ofReal_tsum_of_nonneg hnn hs]
  exact ENNReal.ofReal_lt_top

/-- If the layers vanish beyond `M` at `(t, x)`, the layer sum is the finite sum over
`1 ≤ j ≤ M`. -/
private theorem thm_7_2_b_lsum_eq_sum {g : ℕ → ℝ → R2 → ℝ} {M : ℕ} {t : ℝ} {x : R2}
    (h : ∀ m : ℕ, M < m → g m t x = 0) :
    Fields.layerSum g t x = ∑ j ∈ Finset.Ico 1 (M + 1), g j t x := by
  unfold Fields.layerSum
  rw [tsum_eq_sum (s := Finset.Ico 1 (M + 1))]
  · refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_Ico] at hj
    simp [hj.1]
  · intro j hj
    rw [Finset.mem_Ico, not_and_or, not_le, not_lt] at hj
    rcases hj with hj | hj
    · have : ¬ (1 ≤ j) := by omega
      simp [this]
    · simp [h j (by omega)]

/-- Mixed partial derivatives commute with finite sums of fields smooth on a time slab. -/
private theorem thm_7_2_b_mixedPartial_finsum {S : Set ℝ} (hS : IsTimeSlab S) {g : ℕ → ℝ → R2 → ℝ}
    (a : ℕ) (w : List (Fin 2)) (s : Finset ℕ)
    (hg : ∀ j ∈ s, ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ g j z.1 z.2) (S ×ˢ univ)) :
    ∀ t ∈ S, ∀ x : R2, mixedPartial a w (fun τ y ↦ ∑ j ∈ s, g j τ y) t x
      = ∑ j ∈ s, mixedPartial a w (g j) t x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro t ht x
    simp only [Finset.sum_empty]
    have hz : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ (fun (_ : ℝ) (_ : R2) ↦ (0 : ℝ)) z.1 z.2)
        (S ×ˢ univ) := contDiffOn_const
    have h := Planar.SubstNormBoundsStatement.e33_mixedPartial_sub hS
        (g₁ := fun (_ : ℝ) (_ : R2) ↦ (0 : ℝ))
      (g₂ := fun (_ : ℝ) (_ : R2) ↦ (0 : ℝ)) hz hz a w t ht x
    simp only [sub_self] at h
    exact h
  | insert j s hj ih =>
    intro t ht x
    have hgj := hg j (Finset.mem_insert_self j s)
    have hgs : ∀ i ∈ s, ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ g i z.1 z.2) (S ×ˢ univ) :=
      fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)
    have hsum : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ ∑ i ∈ s, g i z.1 z.2) (S ×ˢ univ) :=
      ContDiffOn.sum fun i hi ↦ hgs i hi
    rw [Finset.sum_insert hj]
    have hc := Planar.SubstNormBoundsStatement.e33_mixedPartial_congr_on hS
      (g₁ := fun τ y ↦ ∑ i ∈ insert j s, g i τ y) (g₂ := fun τ y ↦ g j τ y + ∑ i ∈ s, g i τ y)
      (fun τ _ y ↦ Finset.sum_insert hj) a w t ht x
    rw [hc, Planar.SubstNormBoundsStatement.e33_mixedPartial_add hS hgj hsum a w
        t ht x, ih hgs t ht x]

/-- Space-time `C^k` norm of an assembled field: if `F = F_b + Σ_m G_m` on `[0, T)`, only finitely
many layers are nonzero before each `τ < T`, and all pieces are smooth, then `‖F‖_{C^k}` is at most
`‖F_b‖_{C^k} + Σ_{m ≥ 1} ‖G_m‖_{C^k}`. -/
theorem cnormST_total_le {T : ℝ} {F Fb : ℝ → R2 → ℝ} {G : ℕ → ℝ → R2 → ℝ}
    (htel : ∀ t ∈ Ico 0 T, ∀ x : R2, F t x = Fb t x + Fields.layerSum G t x)
    (hfin : ∀ τ : ℝ, τ < T → ∃ M : ℕ, ∀ m : ℕ, M < m → ∀ t ∈ Icc 0 τ, ∀ x : R2, G m t x = 0)
    (hb : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ Fb z.1 z.2) (Ico 0 T ×ˢ univ))
    (hG : ∀ m : ℕ, 1 ≤ m → ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ G m z.1 z.2) (Ico 0 T ×ˢ univ))
    (k : ℕ) :
    cnormST (Ico 0 T) k F ≤
      cnormST (Ico 0 T) k Fb + ∑' m : ℕ, if 1 ≤ m then cnormST (Ico 0 T) k (G m) else 0 := by
  refine Planar.SubstNormBoundsStatement.e33_cnormST_le_of_forall fun a w haw t ht x ↦ ?_
  obtain ⟨τ, htτ, hτT⟩ := exists_between ht.2
  have hτ0 : 0 < τ := lt_of_le_of_lt ht.1 htτ
  have hS' : IsTimeSlab (Ico 0 τ) := OwnedForces.isTimeSlab_Ico hτ0
  have hsub : Ico (0 : ℝ) τ ×ˢ (univ : Set R2) ⊆ Ico 0 T ×ˢ univ :=
    prod_mono (Ico_subset_Ico_right hτT.le) Subset.rfl
  have ht' : t ∈ Ico 0 τ := ⟨ht.1, htτ⟩
  obtain ⟨M, hM⟩ := hfin τ hτT
  have hloc : ∀ s ∈ Ico 0 τ, ∀ y : R2,
      F s y = Fb s y + ∑ j ∈ Finset.Ico 1 (M + 1), G j s y := by
    intro s hs y
    rw [htel s ⟨hs.1, lt_trans hs.2 hτT⟩ y,
      thm_7_2_b_lsum_eq_sum (fun m hm ↦ hM m hm s ⟨hs.1, hs.2.le⟩ y)]
  have hGs : ∀ j ∈ Finset.Ico 1 (M + 1),
      ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ G j z.1 z.2) (Ico 0 τ ×ˢ univ) :=
    fun j hj ↦ (hG j (Finset.mem_Ico.mp hj).1).mono hsub
  have hsum : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ ∑ j ∈ Finset.Ico 1 (M + 1), G j z.1 z.2)
      (Ico 0 τ ×ˢ univ) := ContDiffOn.sum fun j hj ↦ hGs j hj
  have hmp : mixedPartial a w F t x
      = mixedPartial a w Fb t x + ∑ j ∈ Finset.Ico 1 (M + 1), mixedPartial a w (G j) t x := by
    rw [Planar.SubstNormBoundsStatement.e33_mixedPartial_congr_on hS' hloc a w t ht',
      Planar.SubstNormBoundsStatement.e33_mixedPartial_add hS' (hb.mono hsub) hsum a w t ht',
      thm_7_2_b_mixedPartial_finsum hS' a w _ hGs t ht' x]
  have h1 : (‖mixedPartial a w Fb t x‖₊ : ℝ≥0∞) ≤ cnormST (Ico 0 T) k Fb :=
    Planar.MixedDerivBridge.mixedBridge_nnnorm_mixedPartial_le_cnormST _ _ _ _ haw Fb _ ht x
  have h2 : ∀ j ∈ Finset.Ico 1 (M + 1), (‖mixedPartial a w (G j) t x‖₊ : ℝ≥0∞)
      ≤ (if 1 ≤ j then cnormST (Ico 0 T) k (G j) else 0) := by
    intro j hj
    rw [ite_eq_left (Finset.mem_Ico.mp hj).1]
    exact Planar.MixedDerivBridge.mixedBridge_nnnorm_mixedPartial_le_cnormST _ _ _ _ haw (G j) _
      ht x
  calc (‖mixedPartial a w F t x‖₊ : ℝ≥0∞)
      = (‖mixedPartial a w Fb t x + ∑ j ∈ Finset.Ico 1 (M + 1), mixedPartial a w (G j) t x‖₊ :
          ℝ≥0∞) := by rw [hmp]
    _ ≤ (‖mixedPartial a w Fb t x‖₊ : ℝ≥0∞)
          + ∑ j ∈ Finset.Ico 1 (M + 1), (‖mixedPartial a w (G j) t x‖₊ : ℝ≥0∞) := by
        refine le_trans (ENNReal.coe_le_coe.mpr (nnnorm_add_le _ _)) ?_
        rw [ENNReal.coe_add]
        refine add_le_add le_rfl ?_
        refine le_trans (ENNReal.coe_le_coe.mpr (nnnorm_sum_le _ _)) ?_
        rw [ENNReal.ofNNReal_finsetSum]
    _ ≤ cnormST (Ico 0 T) k Fb
          + ∑ j ∈ Finset.Ico 1 (M + 1), (if 1 ≤ j then cnormST (Ico 0 T) k (G j) else 0) :=
        add_le_add h1 (Finset.sum_le_sum h2)
    _ ≤ cnormST (Ico 0 T) k Fb + ∑' m : ℕ, (if 1 ≤ m then cnormST (Ico 0 T) k (G m) else 0) :=
        add_le_add le_rfl (ENNReal.sum_le_tsum _)

/-- The bound of `cnormST_total_le` split at `k'`: the base, the finitely many layers
with `k_m < k'`, and a tail bound for the others. -/
theorem cnormST_le_head_add_tail {T : ℝ} {F Fb : ℝ → R2 → ℝ} {G : ℕ → ℝ → R2 → ℝ}
    (htel : ∀ t ∈ Ico 0 T, ∀ x : R2, F t x = Fb t x + Fields.layerSum G t x)
    (hfin : ∀ τ : ℝ, τ < T → ∃ M : ℕ, ∀ m : ℕ, M < m → ∀ t ∈ Icc 0 τ, ∀ x : R2, G m t x = 0)
    (hb : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ Fb z.1 z.2) (Ico 0 T ×ˢ univ))
    (hG : ∀ m : ℕ, 1 ≤ m → ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ G m z.1 z.2) (Ico 0 T ×ˢ univ))
    {kseq : ℕ → ℕ} (k' : ℕ) {tail : ℕ → ℝ≥0∞}
    (hsmall : ∀ m : ℕ, 1 ≤ m → k' ≤ kseq m → cnormST (Ico 0 T) k' (G m) ≤ tail m) :
    cnormST (Ico 0 T) k' F ≤
      cnormST (Ico 0 T) k' Fb +
        (∑' m : ℕ, if 1 ≤ m ∧ kseq m < k' then cnormST (Ico 0 T) k' (G m) else 0) +
        ∑' m : ℕ, if 1 ≤ m then tail m else 0 := by
  refine le_trans (cnormST_total_le htel hfin hb hG k') ?_
  rw [add_assoc]
  exact add_le_add le_rfl (thm_7_2_b_split_tsum k' hsmall)

/-- The `C^k` norm of a curl is at most the sum of the `C^{k+1}` norms of the two components. -/
private theorem thm_7_2_b_cnormST_curl_le {S : Set ℝ} (hS : IsTimeSlab S) {E : ℝ → R2 → ℝ}
    {F : ℝ → R2 → R2}
    (hF : ∀ i : Fin 2, ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ (F z.1 z.2) i) (S ×ˢ univ))
    (hcurl : ∀ t ∈ S, ∀ x : R2, E t x = curl2 (F t) x) (k : ℕ) :
    cnormST S k E ≤ cnormST S (k + 1) (fun t x ↦ (F t x) 1) +
      cnormST S (k + 1) (fun t x ↦ (F t x) 0) := by
  have h1 : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ pd 0 (fun y ↦ (F z.1 y) 1) z.2) (S ×ˢ univ) :=
    Planar.SubstPressureStatement.contDiffOn_pd hS (g := fun t y ↦ (F t y) 1) (hF 1) 0
  have h0 : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ pd 1 (fun y ↦ (F z.1 y) 0) z.2) (S ×ˢ univ) :=
    Planar.SubstPressureStatement.contDiffOn_pd hS (g := fun t y ↦ (F t y) 0) (hF 0) 1
  have hE : ∀ t ∈ S, ∀ x : R2,
      E t x = pd 0 (fun y ↦ (F t y) 1) x - pd 1 (fun y ↦ (F t y) 0) x := fun t ht x ↦ by
    rw [hcurl t ht x]; rfl
  rw [Planar.SubstNormBoundsStatement.e33_cnormST_congr hS hE k]
  refine le_trans (Planar.SubstNormBoundsStatement.e33_cnormST_sub_le hS k h1 h0) (add_le_add ?_ ?_)
  · exact Planar.SubstNormBoundsStatement.e33_cnormST_pd_le S k (fun t y ↦ (F t y) 1) 0
  · exact Planar.SubstNormBoundsStatement.e33_cnormST_pd_le S k (fun t y ↦ (F t y) 0) 1

/-- If both components have `C^{k+1}` norm at most `b`, the curl has `C^k` norm at most `2 b`. -/
theorem cnormST_curl2_le_two_mul {S : Set ℝ} (hS : IsTimeSlab S) {E : ℝ → R2 → ℝ}
    {F : ℝ → R2 → R2}
    (hF : ∀ i : Fin 2, ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ (F z.1 z.2) i) (S ×ˢ univ))
    (hcurl : ∀ t ∈ S, ∀ x : R2, E t x = curl2 (F t) x) (k : ℕ) {b : ℝ≥0∞}
    (hb : ∀ i : Fin 2, cnormST S (k + 1) (fun t x ↦ (F t x) i) ≤ b) :
    cnormST S k E ≤ 2 * b := by
  rw [two_mul]
  exact le_trans (thm_7_2_b_cnormST_curl_le hS hF hcurl k) (add_le_add (hb 1) (hb 0))

/-- A spatial partial derivative of a time section is the corresponding derivative of the joint
function within `S × R2`. -/
private theorem thm_7_2_c_pd_section {S : Set ℝ} {g : ℝ × R2 → ℝ}
    (hg : ContDiffOn ℝ ∞ g (S ×ˢ univ)) {t : ℝ} (ht : t ∈ S) (x : R2) (j : Fin 2) :
    pd j (fun y ↦ g (t, y)) x = fderivWithin ℝ g (S ×ˢ univ) (t, x) ((0 : ℝ), e j) := by
  have hd : HasFDerivWithinAt g (fderivWithin ℝ g (S ×ˢ univ) (t, x)) (S ×ˢ univ) (t, x) :=
    (hg.differentiableOn (by simp) (t, x) ⟨ht, mem_univ _⟩).hasFDerivWithinAt
  have h2 : HasFDerivWithinAt (fun y : R2 ↦ ((t, y) : ℝ × R2)) (ContinuousLinearMap.inr ℝ ℝ R2)
      univ x := (hasFDerivAt_prodMk_right t x).hasFDerivWithinAt
  have h3 : HasFDerivAt (fun y ↦ g (t, y))
      ((fderivWithin ℝ g (S ×ˢ univ) (t, x)).comp (ContinuousLinearMap.inr ℝ ℝ R2)) x :=
    (hd.comp x h2 (fun y _ ↦ ⟨ht, mem_univ _⟩)).hasFDerivAt_of_univ
  rw [pd, h3.fderiv]
  simp

/-- Spatial partial derivatives of a jointly smooth function on `[0, T] × R2` are jointly
continuous. -/
private theorem thm_7_2_c_pd_section_continuousOn {T : ℝ} (hT : 0 < T) {g : ℝ × R2 → ℝ}
    (hg : ContDiffOn ℝ ∞ g (Icc 0 T ×ˢ univ)) (j : Fin 2) :
    ContinuousOn (fun z : ℝ × R2 ↦ pd j (fun y ↦ g (z.1, y)) z.2) (Icc 0 T ×ˢ univ) := by
  have hU : UniqueDiffOn ℝ (Icc (0 : ℝ) T ×ˢ (univ : Set R2)) :=
    (uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ
  have hD : ContinuousOn (fun z : ℝ × R2 ↦ fderivWithin ℝ g (Icc 0 T ×ˢ univ) z ((0 : ℝ), e j))
      (Icc 0 T ×ˢ univ) :=
    ((hg.fderivWithin hU (m := ∞) le_rfl).continuousOn).clm_apply continuousOn_const
  refine hD.congr (fun z hz ↦ ?_)
  exact thm_7_2_c_pd_section hg hz.1 z.2 j

/-- Time sections of a function continuous on `[0, T] × R2` are continuous. -/
private theorem thm_7_2_c_section_continuous {T : ℝ} {g : ℝ × R2 → ℝ}
    (hg : ContinuousOn g (Icc 0 T ×ˢ univ)) {t : ℝ} (ht : t ∈ Icc 0 T) :
    Continuous (fun y : R2 ↦ g (t, y)) := by
  have h : Continuous (fun y : R2 ↦ ((t, y) : ℝ × R2)) := by fun_prop
  exact hg.comp_continuous h (fun y ↦ ⟨ht, mem_univ _⟩)

/-- Mean zero persists to the endpoint: if `g` is continuous on `[0, T] × R2`, supported in a fixed
ball and has zero spatial integral for `t < T`, then also at `t = T`. -/
private theorem thm_7_2_c_integral_endpoint {T : ℝ} (hT : 0 < T) {g : ℝ × R2 → ℝ}
    (hg : ContinuousOn g (Icc 0 T ×ˢ univ)) {R : ℝ}
    (hsupp : ∀ t ∈ Icc 0 T, ∀ x : R2, R < ‖x‖ → g (t, x) = 0)
    (hzero : ∀ t ∈ Ico 0 T, ∫ x, g (t, x) = 0) :
    ∫ x, g (T, x) = 0 := by
  have hcont : Continuous (Function.uncurry (fun (s : Icc (0 : ℝ) T) (y : R2) ↦ g (s.1, y))) := by
    have h1 : Continuous (fun p : Icc (0 : ℝ) T × R2 ↦ ((p.1 : ℝ), p.2)) := by fun_prop
    exact hg.comp_continuous h1 (fun p ↦ ⟨p.1.2, mem_univ _⟩)
  have hpar : Continuous (fun s : Icc (0 : ℝ) T ↦
      ∫ y in Metric.closedBall (0 : R2) R, g (s.1, y)) :=
    continuous_parametric_integral_of_continuous hcont (isCompact_closedBall _ _)
  have hball : ∀ t ∈ Icc 0 T, ∫ y in Metric.closedBall (0 : R2) R, g (t, y) = ∫ y, g (t, y) := by
    intro t ht
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro y hy
    rw [Metric.mem_closedBall, dist_zero_right, not_le] at hy
    exact hsupp t ht y hy
  have hclosed :
      IsClosed {s : Icc (0 : ℝ) T | ∫ y in Metric.closedBall (0 : R2) R, g (s.1, y) = 0} :=
    isClosed_eq hpar continuous_const
  have hTmem : (⟨T, ⟨hT.le, le_rfl⟩⟩ : Icc (0 : ℝ) T) ∈
      closure {s : Icc (0 : ℝ) T | (s : ℝ) < T} := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨d, hd0, hdε, hdT⟩ : ∃ d : ℝ, 0 < d ∧ d < ε ∧ d < T :=
      ⟨min (ε / 2) (T / 2), by positivity, by grind, by grind⟩
    refine ⟨⟨T - d, ⟨by linarith, by linarith⟩⟩, by change T - d < T; linarith, ?_⟩
    change dist T (T - d) < ε
    rw [Real.dist_eq, show T - (T - d) = d by ring, abs_of_pos hd0]
    exact hdε
  have hsub : {s : Icc (0 : ℝ) T | (s : ℝ) < T} ⊆
      {s : Icc (0 : ℝ) T | ∫ y in Metric.closedBall (0 : R2) R, g (s.1, y) = 0} := by
    intro s hs
    change ∫ y in Metric.closedBall (0 : R2) R, g (s.1, y) = 0
    rw [hball s.1 s.2]
    exact hzero s.1 ⟨s.2.1, hs⟩
  have hmem := (closure_minimal hsub hclosed) hTmem
  have hTmem' : (T : ℝ) ∈ Icc 0 T := ⟨hT.le, le_rfl⟩
  rw [← hball T hTmem']
  exact hmem

/-- A function vanishing outside the ball of radius `R` has topological support in the closed
ball. -/
theorem tsupport_subset_closedBall {E' : Type*} [Zero E'] {f : R2 → E'} {R : ℝ}
    (h : ∀ x : R2, R < ‖x‖ → f x = 0) : tsupport f ⊆ Metric.closedBall (0 : R2) R := by
  apply closure_minimal _ Metric.isClosed_closedBall
  intro x hx
  rw [Metric.mem_closedBall, dist_zero_right]
  by_contra hlt
  exact hx (h x (lt_of_not_ge hlt))

/-- Extension of the forces to the closed slab (from Lemma 3.4): smooth forces on `[0, T)` that are
odd (the vorticity force even), supported in the ball of radius `R`, with `curl f_u = E` and
`∫ E = 0`, extend to smooth fields on `[0, T] × R2` with the same symmetry, support, curl and
mean-zero properties. -/
theorem exists_closedSlab_extension {T : ℝ} (hT : 0 < T)
    {fθ E : ℝ → R2 → ℝ} {fu : ℝ → R2 → R2} {R : ℝ}
    (hfθ : SmoothForce T (fun z : ℝ × R2 ↦ fθ z.1 z.2))
    (hfu : ∀ i : Fin 2, SmoothForce T (fun z : ℝ × R2 ↦ (fu z.1 z.2) i))
    (hE : SmoothForce T (fun z : ℝ × R2 ↦ E z.1 z.2))
    (hoddθ : ∀ t ∈ Ico 0 T, ∀ x : R2, fθ t (-x) = -fθ t x)
    (hoddu : ∀ t ∈ Ico 0 T, ∀ x : R2, fu t (-x) = -fu t x)
    (hevE : ∀ t ∈ Ico 0 T, ∀ x : R2, E t (-x) = E t x)
    (hsθ : ∀ t ∈ Ico 0 T, ∀ x : R2, R < ‖x‖ → fθ t x = 0)
    (hsu : ∀ t ∈ Ico 0 T, ∀ x : R2, R < ‖x‖ → fu t x = 0)
    (hsE : ∀ t ∈ Ico 0 T, ∀ x : R2, R < ‖x‖ → E t x = 0)
    (hcurl : ∀ t ∈ Ico 0 T, ∀ x : R2, curl2 (fu t) x = E t x)
    (hmean : ∀ t ∈ Ico 0 T, ∫ x, E t x = 0) :
    ∃ gth : ℝ → R2 → ℝ, ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ gth z.1 z.2) (Icc 0 T ×ˢ univ) ∧
      ∃ gu : ℝ → R2 → R2,
        (∀ i : Fin 2, ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ (gu z.1 z.2) i) (Icc 0 T ×ˢ univ)) ∧
      ∃ gE : ℝ → R2 → ℝ, ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ gE z.1 z.2) (Icc 0 T ×ˢ univ) ∧
      (∀ t ∈ Ico 0 T, gth t = fθ t ∧ gu t = fu t ∧ gE t = E t) ∧
      (∀ t ∈ Icc 0 T,
        (∀ x : R2, gth t (-x) = -gth t x ∧ gu t (-x) = -gu t x ∧ gE t (-x) = gE t x) ∧
        tsupport (gth t) ⊆ Metric.closedBall (0 : R2) R ∧
        tsupport (gu t) ⊆ Metric.closedBall (0 : R2) R ∧
        (∀ x : R2, curl2 (gu t) x = gE t x) ∧
        Integrable (gE t) ∧ ∫ x, gE t x = 0) := by
  have h34 := SmoothExtensionStatement.proof
  obtain ⟨⟨Gθ, hGθs, hGθeq, -, hGθodd, -, hGθsupp⟩, -⟩ := h34 T _ hT hfθ.smooth hfθ.bounded
  obtain ⟨⟨G0, hG0s, hG0eq, -, hG0odd, -, hG0supp⟩, -⟩ := h34 T _ hT (hfu 0).smooth (hfu 0).bounded
  obtain ⟨⟨G1, hG1s, hG1eq, -, hG1odd, -, hG1supp⟩, -⟩ := h34 T _ hT (hfu 1).smooth (hfu 1).bounded
  obtain ⟨⟨GE, hGEs, hGEeq, -, -, hGEeven, hGEsupp⟩, hGEuniq⟩ := h34 T _ hT hE.smooth hE.bounded
  have hclosed : IsClosed (Metric.closedBall (0 : R2) R) := Metric.isClosed_closedBall
  have hout : ∀ x : R2, x ∉ Metric.closedBall (0 : R2) R ↔ R < ‖x‖ := fun x ↦ by norm_num
  have hsplit : ∀ t ∈ Icc (0 : ℝ) T, t ∈ Ico 0 T ∨ t = T := fun t ht ↦
    (lt_or_eq_of_le ht.2).imp (fun h ↦ ⟨ht.1, h⟩) id
  refine ⟨fun t x ↦ Gθ (t, x), hGθs, fun t x ↦ (G0 (t, x)) • e 0 + (G1 (t, x)) • e 1, ?_,
    fun t x ↦ GE (t, x), hGEs, ?_, ?_⟩
  · intro i
    fin_cases i
    · exact (hG0s.congr (fun z _ ↦ by simp [e])).mono Subset.rfl
    · exact (hG1s.congr (fun z _ ↦ by simp [e])).mono Subset.rfl
  · intro t ht
    refine ⟨funext fun x ↦ hGθeq (t, x) ⟨ht, mem_univ _⟩, funext fun x ↦ ?_,
      funext fun x ↦ hGEeq (t, x) ⟨ht, mem_univ _⟩⟩
    change (G0 (t, x)) • e 0 + (G1 (t, x)) • e 1 = fu t x
    rw [hG0eq (t, x) ⟨ht, mem_univ _⟩, hG1eq (t, x) ⟨ht, mem_univ _⟩]
    exact (eq_smul_e_add_smul_e (fu t x)).symm
  · have hc0 : ∀ s : ℝ, ∀ y : R2, ((G0 (s, y)) • e 0 + (G1 (s, y)) • e 1 : R2) 0 = G0 (s, y) := by
      intro s y; simp [e]
    have hc1 : ∀ s : ℝ, ∀ y : R2, ((G0 (s, y)) • e 0 + (G1 (s, y)) • e 1 : R2) 1 = G1 (s, y) := by
      intro s y; simp [e]
    have hu0 : ∀ s ∈ Ico 0 T, ∀ y : R2, (fu s (-y)) 0 = -(fu s y) 0 := by
      intro s hs y; rw [hoddu s hs y]; rfl
    have hu1 : ∀ s ∈ Ico 0 T, ∀ y : R2, (fu s (-y)) 1 = -(fu s y) 1 := by
      intro s hs y; rw [hoddu s hs y]; rfl
    have hsu0 : ∀ s ∈ Ico 0 T, ∀ y : R2, R < ‖y‖ → (fu s y) 0 = 0 := by
      intro s hs y hy; rw [hsu s hs y hy]; rfl
    have hsu1 : ∀ s ∈ Ico 0 T, ∀ y : R2, R < ‖y‖ → (fu s y) 1 = 0 := by
      intro s hs y hy; rw [hsu s hs y hy]; rfl
    have hθT : ∀ x : R2, Gθ (T, -x) = -Gθ (T, x) := hGθodd hoddθ
    have h0T : ∀ x : R2, G0 (T, -x) = -G0 (T, x) := hG0odd hu0
    have h1T : ∀ x : R2, G1 (T, -x) = -G1 (T, x) := hG1odd hu1
    have hET : ∀ x : R2, GE (T, -x) = GE (T, x) := hGEeven hevE
    have hvθT : ∀ x : R2, R < ‖x‖ → Gθ (T, x) = 0 := fun x hx ↦
      hGθsupp _ hclosed (fun s hs y hy ↦ hsθ s hs y ((hout y).mp hy)) x ((hout x).mpr hx)
    have hv0T : ∀ x : R2, R < ‖x‖ → G0 (T, x) = 0 := fun x hx ↦
      hG0supp _ hclosed (fun s hs y hy ↦ hsu0 s hs y ((hout y).mp hy)) x ((hout x).mpr hx)
    have hv1T : ∀ x : R2, R < ‖x‖ → G1 (T, x) = 0 := fun x hx ↦
      hG1supp _ hclosed (fun s hs y hy ↦ hsu1 s hs y ((hout y).mp hy)) x ((hout x).mpr hx)
    have hvET : ∀ x : R2, R < ‖x‖ → GE (T, x) = 0 := fun x hx ↦
      hGEsupp _ hclosed (fun s hs y hy ↦ hsE s hs y ((hout y).mp hy)) x ((hout x).mpr hx)
    have hvE : ∀ s ∈ Icc 0 T, ∀ y : R2, R < ‖y‖ → GE (s, y) = 0 := by
      intro s hs y hy
      rcases hsplit s hs with h | h
      · rw [hGEeq (s, y) ⟨h, mem_univ _⟩]; exact hsE s h y hy
      · rw [h]; exact hvET y hy
    have hmeanT : ∫ x, GE (T, x) = 0 := by
      refine thm_7_2_c_integral_endpoint hT hGEs.continuousOn hvE ?_
      intro s hs
      have : (fun y : R2 ↦ GE (s, y)) = E s := funext fun y ↦ hGEeq (s, y) ⟨hs, mem_univ _⟩
      rw [this]; exact hmean s hs
    have hcurl' : ∀ z ∈ Icc 0 T ×ˢ (univ : Set R2),
        curl2 (fun y ↦ (G0 (z.1, y)) • e 0 + (G1 (z.1, y)) • e 1) z.2 = GE z := by
      have hL : ContinuousOn (fun z : ℝ × R2 ↦
          curl2 (fun y ↦ (G0 (z.1, y)) • e 0 + (G1 (z.1, y)) • e 1) z.2) (Icc 0 T ×ˢ univ) := by
        have h0 := thm_7_2_c_pd_section_continuousOn hT hG0s 1
        have h1 := thm_7_2_c_pd_section_continuousOn hT hG1s 0
        refine (h1.sub h0).congr (fun z _ ↦ ?_)
        simp only [curl2, hc0, hc1, Pi.sub_apply]
      have hagreeL : ∀ z ∈ Ico 0 T ×ˢ (univ : Set R2),
          (fun z : ℝ × R2 ↦ curl2 (fun y ↦ (G0 (z.1, y)) • e 0 + (G1 (z.1, y)) • e 1) z.2) z
            = E z.1 z.2 := by
        rintro ⟨s, y⟩ ⟨hs, -⟩
        have hfun : (fun y' ↦ (G0 (s, y')) • e 0 + (G1 (s, y')) • e 1) = fu s := by
          funext y'
          rw [hG0eq (s, y') ⟨hs, mem_univ _⟩, hG1eq (s, y') ⟨hs, mem_univ _⟩]
          exact (eq_smul_e_add_smul_e (fu s y')).symm
        change curl2 (fun y' ↦ (G0 (s, y')) • e 0 + (G1 (s, y')) • e 1) y = E s y
        rw [hfun]
        exact hcurl s hs y
      have hagreeR : ∀ z ∈ Ico 0 T ×ˢ (univ : Set R2), GE z = E z.1 z.2 :=
        fun z hz ↦ hGEeq z hz
      exact hGEuniq _ _ hL hGEs.continuousOn hagreeL hagreeR
    intro t ht
    beta_reduce
    refine ⟨fun x ↦ ?_, tsupport_subset_closedBall (fun x hx ↦ ?_),
      tsupport_subset_closedBall (fun x hx ↦ ?_), fun x ↦ hcurl' (t, x) ⟨ht, mem_univ _⟩, ?_, ?_⟩
    · rcases hsplit t ht with h | h
      · refine ⟨?_, ?_, ?_⟩
        · rw [hGθeq (t, -x) ⟨h, mem_univ _⟩, hGθeq (t, x) ⟨h, mem_univ _⟩]; exact hoddθ t h x
        · rw [hG0eq (t, -x) ⟨h, mem_univ _⟩, hG1eq (t, -x) ⟨h, mem_univ _⟩,
            hG0eq (t, x) ⟨h, mem_univ _⟩, hG1eq (t, x) ⟨h, mem_univ _⟩,
            ← eq_smul_e_add_smul_e (fu t (-x)), ← eq_smul_e_add_smul_e (fu t x)]
          exact hoddu t h x
        · rw [hGEeq (t, -x) ⟨h, mem_univ _⟩, hGEeq (t, x) ⟨h, mem_univ _⟩]; exact hevE t h x
      · rw [h]
        refine ⟨hθT x, ?_, hET x⟩
        rw [h0T x, h1T x, neg_smul, neg_smul, neg_add]
    · rcases hsplit t ht with h | h
      · rw [hGθeq (t, x) ⟨h, mem_univ _⟩]; exact hsθ t h x hx
      · rw [h]; exact hvθT x hx
    · change ((G0 (t, x)) • e 0 + (G1 (t, x)) • e 1 : R2) = 0
      rcases hsplit t ht with h | h
      · rw [hG0eq (t, x) ⟨h, mem_univ _⟩, hG1eq (t, x) ⟨h, mem_univ _⟩, hsu0 t h x hx,
          hsu1 t h x hx, zero_smul, zero_smul, add_zero]
      · rw [h, hv0T x hx, hv1T x hx, zero_smul, zero_smul, add_zero]
    · have hcont : Continuous (fun y : R2 ↦ GE (t, y)) :=
        thm_7_2_c_section_continuous hGEs.continuousOn ht
      exact hcont.integrable_of_hasCompactSupport
        (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : R2) R)
          (fun y hy ↦ by
            rw [Metric.mem_closedBall, dist_zero_right]
            by_contra hlt
            exact hy (hvE t ht y (lt_of_not_ge hlt))))
    · rcases hsplit t ht with h | h
      · have : (fun y : R2 ↦ GE (t, y)) = E t := funext fun y ↦ hGEeq (t, y) ⟨h, mem_univ _⟩
        rw [this]; exact hmean t h
      · rw [h]; exact hmeanT

/-- The constant `CMconst r R` is nonnegative. -/
private theorem thm_7_2_c_CM_nonneg (r : ℕ) (R : ℝ) : 0 ≤ Assembly.CMconst r R := by
  unfold Assembly.CMconst
  positivity

/-- The constant `CMconst r R` is monotone in `r`. -/
private theorem thm_7_2_c_CM_mono {r q : ℕ} (h : r ≤ q) (R : ℝ) : Assembly.CMconst r R ≤
    Assembly.CMconst q R := by
  unfold Assembly.CMconst
  have hm : (1 : ℝ) ≤ max 1 R := le_max_left 1 R
  have hc : (Nat.choose (r + 2) 2 : ℝ) ≤ (Nat.choose (q + 2) 2 : ℝ) := by
    exact_mod_cast Nat.choose_mono 2 (by omega)
  have hp : (max 1 R) ^ r ≤ (max 1 R) ^ q := pow_le_pow_right₀ hm h
  gcongr

/-- Iterated spatial derivatives of iterated time derivatives are the mixed partials, on a time
slab. -/
private theorem thm_7_2_c_iterPartial_pdt_iterate {S : Set ℝ} (hS : IsTimeSlab S) {g : ℝ → R2 → ℝ}
    (hg : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ g z.1 z.2) (S ×ˢ univ)) (a : ℕ) (w : List (Fin 2)) :
    ∀ t ∈ S, ∀ x : R2, iteratedPartialDeriv w ((pdt^[a]) g t) x = mixedPartial a w g t x := by
  induction a generalizing g with
  | zero => intro t _ x; rfl
  | succ a ih =>
    intro t ht x
    rw [Function.iterate_succ_apply,
        ← Planar.SubstNormBoundsStatement.e33_mixedPartial_pdt hS hg a w t ht x]
    exact ih (Planar.SubstPressureStatement.contDiffOn_pdt hS hg) t ht x

/-- The spatial `C^r` norm of `∂_t^a g` at a time of the slab is at most the space-time `C^q` norm
of `g`, for `a + r ≤ q`. -/
private theorem thm_7_2_c_cnorm_section_le {S : Set ℝ} (hS : IsTimeSlab S) {g : ℝ → R2 → ℝ}
    (hg : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ g z.1 z.2) (S ×ˢ univ)) {a r q : ℕ} (harq : a + r ≤ q)
    {t : ℝ} (ht : t ∈ S) : cnorm r ((pdt^[a]) g t) ≤ cnormST S q g := by
  unfold cnorm Analysis.cnormOn
  refine iSup_le fun w ↦ iSup_le fun hw ↦ iSup_le fun x ↦ iSup_le fun _ ↦ ?_
  rw [thm_7_2_c_iterPartial_pdt_iterate hS hg a w t ht x]
  exact Planar.MixedDerivBridge.mixedBridge_nnnorm_mixedPartial_le_cnormST _ _ _ _ (by omega) g _
    ht x

/-- For `g` smooth on a slab and supported in the ball of radius `R`, the `X_q` norm is at most
`(1 + CMconst q R)` times the space-time `C^q` norm (using Lemma 3.1(f)). -/
theorem XqNormST_le {S : Set ℝ} (hS : IsTimeSlab S)
    {g : ℝ → R2 → ℝ}
    (hg : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ g z.1 z.2) (S ×ˢ univ)) {R : ℝ} (hR : 0 < R)
    (hsupp : ∀ t ∈ S, ∀ x : R2, R < ‖x‖ → g t x = 0) (q : ℕ) :
    Assembly.XqNormST S q g ≤ (1 + ENNReal.ofReal (Assembly.CMconst q R)) * cnormST S q g := by
  by_cases htop : cnormST S q g = ⊤
  · rw [htop, ENNReal.mul_top (by positivity)]
    exact le_top
  have hB : ∀ (a : ℕ) (w : List (Fin 2)), a + w.length ≤ q → ∀ t ∈ S, ∀ x : R2,
      |iteratedPartialDeriv w ((pdt^[a]) g t) x| ≤ (cnormST S q g).toReal := by
    intro a w haw t ht x
    rw [thm_7_2_c_iterPartial_pdt_iterate hS hg a w t ht x, ← Real.norm_eq_abs, ← coe_nnnorm]
    have h :=
      Planar.MixedDerivBridge.mixedBridge_nnnorm_mixedPartial_le_cnormST S _ _ _ haw g _ ht x
    exact (ENNReal.toReal_mono htop h).trans_eq' (by rw [ENNReal.coe_toReal])
  unfold Assembly.XqNormST
  refine iSup_le fun a ↦ iSup_le fun r ↦ iSup_le fun har ↦ iSup_le fun t ↦ iSup_le fun ht ↦ ?_
  have hsec : ContDiff ℝ ∞ ((pdt^[a]) g t) :=
    Slab.slice_contDiff (Planar.SubstNormBoundsStatement.e33_pdt_iterate_contDiffOn hS hg a) ht
  have hsecr : ContDiff ℝ r ((pdt^[a]) g t) := hsec.of_le (WithTop.coe_le_coe.mpr le_top)
  have hsecsupp : ∀ x : R2, R < ‖x‖ → (pdt^[a]) g t x = 0 := fun x hx ↦
    Planar.SubstNormBoundsStatement.e33_pdt_iterate_vanish hS (fun τ hτ ↦ hsupp τ hτ x hx) a t ht
  have h1 : cnorm r (mixedPartial a [] g t) ≤ cnormST S q g := by
    rw [Planar.SubstNormBoundsStatement.e33_mixedPartial_nil]
    exact thm_7_2_c_cnorm_section_le hS hg har ht
  have h2 : sobolevW1 r ((pdt^[a]) g t) + momentNorm r ((pdt^[a]) g t)
      ≤ Assembly.CMconst r R * (cnormST S q g).toReal := by
    have h := SobolevMomentBoundStatement.proof r R ((pdt^[a]) g t) (cnormST S q g).toReal hR
      hsecr hsecsupp
      (fun w hw x ↦ hB a w (by omega) t ht x)
    unfold Assembly.CMconst
    exact h
  have hsob0 : 0 ≤ sobolevW1 r ((pdt^[a]) g t) :=
    Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ abs_nonneg _
  have hmom0 : 0 ≤ momentNorm r ((pdt^[a]) g t) :=
    Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ abs_nonneg _
  have h3 : ENNReal.ofReal (sobolevW1 r (mixedPartial a [] g t))
      + ENNReal.ofReal (momentNorm r (mixedPartial a [] g t))
      ≤ ENNReal.ofReal (Assembly.CMconst q R) * cnormST S q g := by
    rw [Planar.SubstNormBoundsStatement.e33_mixedPartial_nil, ← ENNReal.ofReal_add hsob0 hmom0]
    calc ENNReal.ofReal (sobolevW1 r ((pdt^[a]) g t) + momentNorm r ((pdt^[a]) g t))
        ≤ ENNReal.ofReal (Assembly.CMconst q R * (cnormST S q g).toReal) := by
          refine ENNReal.ofReal_le_ofReal (le_trans h2 ?_)
          exact mul_le_mul_of_nonneg_right (thm_7_2_c_CM_mono (by omega) R) ENNReal.toReal_nonneg
      _ = ENNReal.ofReal (Assembly.CMconst q R) * cnormST S q g := by
          rw [ENNReal.ofReal_mul (thm_7_2_c_CM_nonneg q R), ENNReal.ofReal_toReal htop]
  calc cnorm r (mixedPartial a [] g t) + ENNReal.ofReal (sobolevW1 r (mixedPartial a [] g t))
        + ENNReal.ofReal (momentNorm r (mixedPartial a [] g t))
      = cnorm r (mixedPartial a [] g t) + (ENNReal.ofReal (sobolevW1 r (mixedPartial a [] g t))
        + ENNReal.ofReal (momentNorm r (mixedPartial a [] g t))) := add_assoc _ _ _
    _ ≤ cnormST S q g + ENNReal.ofReal (Assembly.CMconst q R) * cnormST S q g := add_le_add h1 h3
    _ = (1 + ENNReal.ofReal (Assembly.CMconst q R)) * cnormST S q g := by rw [add_mul, one_mul]

end AffineCore.Construction.Assembly.ForceNorms
