/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Analysis.CNorm.SumProd
import BoussinesqBlowup.Layer.Regularity.RecipeRegOps.PacketOps
import Mathlib.Analysis.Complex.ExponentialBounds

public import EulerBlowup.Layer.Recipe.Tables.SourceBound

/-!
# The iteration hypotheses of the recipe

The strong tables hold for recipe layers (`tablesHoldStrong_of_rows`), which gives the iteration
hypotheses `RingIterHyp`, the envelope and source bounds and Remark 4.70 for the recipe
(`recipe_iterHyp`, `envBound_recipe_ring`, `srcBound_recipe_ring`,
`cnorm_recipe_piece_le_prev_envScale_ring`). The source bound from the rows, the tables and the
recipe layer `recipeLayer` are in `EulerBlowup.Layer.Recipe.Tables.SourceBound`.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff ENNReal
namespace EulerBlowup
open BoussinesqBlowup
namespace Ring
namespace Layer
variable {κ : ℝ} {M : ℕ} {g : RingGeom} {B : NodeBackground g}

/-- A row right side with exponent `a ≤ -2β` is at most the same with constant `max C 1` and
exponent `-2β`. -/
private theorem tablesHoldStrong_of_rows_aux_row (C L F N β a : ℝ) (hL : 1 ≤ L)
    (hN : 1 ≤ N) (hF : 0 ≤ F)
    (ha : a ≤ -(2 * β)) :
    ENNReal.ofReal (C * L ^ C * F * N ^ a) ≤
      ENNReal.ofReal (max C 1 * L ^ max C 1 * F * N ^ (-(2 * β))) := by
  have hL0 : 0 < L := by linarith
  have hN0 : 0 < N := by linarith
  rcases le_or_gt 0 C with hC | hC
  · apply ENNReal.ofReal_le_ofReal
    have h1 : C ≤ max C 1 := le_max_left _ _
    have h2 : L ^ C ≤ L ^ max C 1 := Real.rpow_le_rpow_of_exponent_le hL h1
    have h3 : N ^ a ≤ N ^ (-(2 * β)) := Real.rpow_le_rpow_of_exponent_le hN ha
    have h4 : 0 ≤ L ^ C := (Real.rpow_pos_of_pos hL0 C).le
    have h5 : 0 ≤ N ^ a := (Real.rpow_pos_of_pos hN0 a).le
    have h6 : (0 : ℝ) ≤ max C 1 := hC.trans h1
    have h7 : 0 ≤ L ^ max C 1 := (Real.rpow_pos_of_pos hL0 _).le
    calc C * L ^ C * F * N ^ a ≤ max C 1 * L ^ max C 1 * F * N ^ a := by
          apply mul_le_mul_of_nonneg_right _ h5
          apply mul_le_mul_of_nonneg_right _ hF
          exact mul_le_mul h1 h2 h4 h6
      _ ≤ max C 1 * L ^ max C 1 * F * N ^ (-(2 * β)) := by
          apply mul_le_mul_of_nonneg_left h3
          exact mul_nonneg (mul_nonneg h6 h7) hF
  · have hneg : C * L ^ C * F * N ^ a ≤ 0 := by
      have h4 : 0 < L ^ C := Real.rpow_pos_of_pos hL0 C
      have h5 : 0 < N ^ a := Real.rpow_pos_of_pos hN0 a
      have : C * L ^ C ≤ 0 := (mul_neg_of_neg_of_pos hC h4).le
      have : C * L ^ C * F ≤ 0 := mul_nonpos_of_nonpos_of_nonneg this hF
      exact mul_nonpos_of_nonpos_of_nonneg this h5.le
    rw [ENNReal.ofReal_eq_zero.2 hneg]
    exact zero_le

/-- Summing `k` copies of a bound costs a factor `k + 1` in the constant and the exponent. -/
private theorem tablesHoldStrong_of_rows_aux_card (k : ℕ) (C₁ L G : ℝ) (hC : 1 ≤ C₁)
    (hL : 1 ≤ L) (hG : 0 ≤ G) :
    (k : ℝ) * (C₁ * L ^ C₁ * G) ≤ ((k + 1) * C₁) * L ^ ((k + 1) * C₁) * G := by
  have hL0 : 0 < L := by linarith
  have h1 : C₁ ≤ (k + 1) * C₁ := by nlinarith
  have h2 : L ^ C₁ ≤ L ^ ((k + 1) * C₁) := Real.rpow_le_rpow_of_exponent_le hL h1
  have h3 : 0 ≤ L ^ C₁ := (Real.rpow_pos_of_pos hL0 _).le
  have h4 : (k : ℝ) * C₁ ≤ (k + 1) * C₁ := by nlinarith
  calc (k : ℝ) * (C₁ * L ^ C₁ * G) = ((k : ℝ) * C₁) * L ^ C₁ * G := by ring
    _ ≤ ((k + 1) * C₁) * L ^ ((k + 1) * C₁) * G := by
        apply mul_le_mul_of_nonneg_right _ hG
        exact mul_le_mul h4 h2 h3 (by nlinarith)

/-- Summing the rows of a table with exponents at most `-2β` gives a source bound with exponent
`-2β` and constant `17 max C 1`. -/
private theorem tablesHoldStrong_of_rows_aux_sum (p : Layer.LayerParams) (R : NodeRecipeKin κ M B)
    (C : ℝ) (j m : ℕ) (s : ℝ)
    (srcΓ : RowGamma → Analysis.Pres) (srcΩ : RowOmega → Analysis.Pres) (resΓ resΩ : Analysis.Pres)
    (hL : 1 ≤ Real.log p.N) (hN : 1 ≤ p.N) (hσ : 0 ≤ B.sigma κ) (h𝔤 : 0 ≤ envScale p R j s)
    (hν : 0 ≤ B.nu κ p.N)
    (hsΓ : ∀ (r : RowGamma) (l : ℕ) (q : Fin 2), ContDiff ℝ m ((srcΓ r).g l q s))
    (hsΩ : ∀ (r : RowOmega) (l : ℕ) (q : Fin 2), ContDiff ℝ m ((srcΩ r).g l q s))
    (hTΓ : SourceTableGamma srcΓ p κ B R C j m s) (hTΩ : SourceTableOmega srcΩ p κ B R C j m s)
    (hE : Exhaustive resΓ resΩ srcΓ srcΩ Analysis.Pres.zero Analysis.Pres.zero) :
    ∀ (l : ℕ) (q : Fin 2),
      Analysis.cnorm m (resΓ.g l q s) ≤
        ENNReal.ofReal ((17 * max C 1) * Real.log p.N ^ (17 * max C 1) * B.sigma κ *
          envScale p R j s *
          Layer.lamPow p m * p.N ^ (-(2 * p.β))) ∧
      Analysis.cnorm m (resΩ.g l q s) ≤
        ENNReal.ofReal (B.nu κ p.N * l *
          ((17 * max C 1) * Real.log p.N ^ (17 * max C 1) * B.sigma κ *
          envScale p R j s * Layer.lamPow p m * p.N ^ (-(2 * p.β)))) := by
  intro l q
  have hβ0 := p.β_pos
  have hβ1 := p.β_le
  have hlam : 0 ≤ Layer.lamPow p m := by
    unfold Layer.lamPow
    exact (Real.rpow_pos_of_pos (by linarith) _).le
  have hF : 0 ≤ B.sigma κ * envScale p R j s * Layer.lamPow p m :=
    mul_nonneg (mul_nonneg hσ h𝔤) hlam
  have hC1 : (1 : ℝ) ≤ max C 1 := le_max_right _ _
  have hL0 : 0 < Real.log p.N := by linarith
  have hrowΓ : ∀ a : ℝ, a ≤ -(2 * p.β) → rowRhsTh p κ B R C j m s a ≤
      ENNReal.ofReal (max C 1 * Real.log p.N ^ max C 1 *
        (B.sigma κ * envScale p R j s * Layer.lamPow p m) *
        p.N ^ (-(2 * p.β))) := by
    intro a ha
    unfold rowRhsTh
    have e : C * Real.log p.N ^ C * B.sigma κ * envScale p R j s * Layer.lamPow p m * p.N ^ a
        = C * Real.log p.N ^ C * (B.sigma κ * envScale p R j s * Layer.lamPow p m) *
          p.N ^ a := by ring
    rw [e]
    exact tablesHoldStrong_of_rows_aux_row C (Real.log p.N) _ p.N p.β a hL hN hF ha
  have hrowΩ : ∀ (l' : ℕ) (a : ℝ), a ≤ -(2 * p.β) → rowRhsOm p κ B R C j m s l' a ≤
      ENNReal.ofReal (B.nu κ p.N * l' * (max C 1 * Real.log p.N ^ max C 1 *
        (B.sigma κ * envScale p R j s * Layer.lamPow p m) * p.N ^ (-(2 * p.β)))) := by
    intro l' a ha
    unfold rowRhsOm
    have hνl : 0 ≤ B.nu κ p.N * l' := mul_nonneg hν (Nat.cast_nonneg l')
    rw [ENNReal.ofReal_mul hνl, ENNReal.ofReal_mul hνl]
    refine mul_le_mul_right ?_ _
    have e : C * Real.log p.N ^ C * B.sigma κ * envScale p R j s * Layer.lamPow p m * p.N ^ a
        = C * Real.log p.N ^ C * (B.sigma κ * envScale p R j s * Layer.lamPow p m) *
          p.N ^ a := by ring
    rw [e]
    exact tablesHoldStrong_of_rows_aux_row C (Real.log p.N) _ p.N p.β a hL hN hF ha
  have e2β : -(2 * p.β) ≤ -(2 * p.β) := le_rfl
  have e13 : -1 + 3 * p.β ≤ -(2 * p.β) := by linarith
  have e1 : (-1 : ℝ) ≤ -(2 * p.β) := by linarith
  have e12 : -1 + 2 * p.β ≤ -(2 * p.β) := by linarith
  have e1m2 : -1 - 2 * p.β ≤ -(2 * p.β) := by linarith
  have e11 : -1 + p.β ≤ -(2 * p.β) := by linarith
  have hzero : ∀ Q : Analysis.Pres, PresVanishes Q → ∀ l q, Analysis.cnorm m (Q.g l q s) = 0 := by
    intro Q hQ l q
    have : Q.g l q s = fun _ ↦ (0 : ℝ) := funext fun x ↦ hQ l q s x
    rw [this, Analysis.cnorm_zero]
  have hΓ : ∀ r : RowGamma, Analysis.cnorm m ((srcΓ r).g l q s) ≤
      ENNReal.ofReal (max C 1 * Real.log p.N ^ max C 1 *
        (B.sigma κ * envScale p R j s * Layer.lamPow p m) *
        p.N ^ (-(2 * p.β))) := by
    intro r
    cases r with
    | G1 => exact (hTΓ.rowG1 l q).trans (hrowΓ _ e2β)
    | G2 => exact (hTΓ.rowG2 l q).trans (hrowΓ _ e2β)
    | G3 => exact (hTΓ.rowG3 l q).trans (hrowΓ _ e2β)
    | G4 => exact (hTΓ.rowG4 l q).trans (hrowΓ _ e2β)
    | G5 => exact (hTΓ.rowG5 l q).trans (hrowΓ _ e13)
    | G6 => rw [hzero _ hTΓ.rowG6]; exact zero_le
    | G7 => rw [hzero _ hTΓ.rowG7]; exact zero_le
  have hΩ : ∀ r : RowOmega, Analysis.cnorm m ((srcΩ r).g l q s) ≤
      ENNReal.ofReal (B.nu κ p.N * l * (max C 1 * Real.log p.N ^ max C 1 *
        (B.sigma κ * envScale p R j s * Layer.lamPow p m) * p.N ^ (-(2 * p.β)))) := by
    intro r
    cases r with
    | O1 => exact (hTΩ.rowO1 l q).trans (hrowΩ l _ e2β)
    | O2 => exact (hTΩ.rowO2 l q).trans (hrowΩ l _ e2β)
    | O3 => exact (hTΩ.rowO3 l q).trans (hrowΩ l _ e1)
    | O4 => exact (hTΩ.rowO4 l q).trans (hrowΩ l _ e1)
    | O5 => exact (hTΩ.rowO5 l q).trans (hrowΩ l _ e2β)
    | O6 => rw [hzero _ hTΩ.rowO6]; exact zero_le
    | O7 => exact (hTΩ.rowO7 l q).trans (hrowΩ l _ e2β)
    | O8 => exact (hTΩ.rowO8 l q).trans (hrowΩ l _ e2β)
    | O9 => exact (hTΩ.rowO9 l q).trans (hrowΩ l _ e12)
    | O10 => exact (hTΩ.rowO10 l q).trans (hrowΩ l _ e1)
    | O11 => exact (hTΩ.rowO11 l q).trans (hrowΩ l _ e1m2)
    | O12 => exact (hTΩ.rowO12 l q).trans (hrowΩ l _ e13)
    | O13 => exact (hTΩ.rowO13 l q).trans (hrowΩ l _ e11)
    | O14 => exact (hTΩ.rowO14 l q).trans (hrowΩ l _ e11)
    | O15 => rw [hzero _ hTΩ.rowO15]; exact zero_le
    | O16 => rw [hzero _ hTΩ.rowO16]; exact zero_le
  have hresΓ : resΓ.g l q s = fun x ↦ ∑ r : RowGamma, (srcΓ r).g l q s x := by
    funext x
    rw [hE.splitGamma l q s x]
    simp [Analysis.Pres.zero]
  have hresΩ : resΩ.g l q s = fun x ↦ ∑ r : RowOmega, (srcΩ r).g l q s x := by
    funext x
    rw [hE.splitOmega l q s x]
    simp [Analysis.Pres.zero]
  have hcardΓ : (Finset.univ : Finset RowGamma).card = 7 := rfl
  have hcardΩ : (Finset.univ : Finset RowOmega).card = 16 := rfl
  have hGpos : 0 ≤ B.sigma κ * envScale p R j s * Layer.lamPow p m * p.N ^ (-(2 * p.β)) :=
    mul_nonneg hF (Real.rpow_pos_of_pos (by linarith) _).le
  have h7 := tablesHoldStrong_of_rows_aux_card 16 (max C 1) (Real.log p.N) _ hC1 hL hGpos
  constructor
  · rw [hresΓ]
    refine (Analysis.cnorm_sum_le m Finset.univ (fun r x ↦ (srcΓ r).g l q s x)
      (fun r _ ↦ hsΓ r l q)).trans ?_
    refine (Finset.sum_le_sum fun r _ ↦ hΓ r).trans ?_
    rw [Finset.sum_const, hcardΓ, nsmul_eq_mul]
    rw [show ((7 : ℕ) : ℝ≥0∞) = ENNReal.ofReal (7 : ℝ) by simp, ← ENNReal.ofReal_mul (by norm_num)]
    apply ENNReal.ofReal_le_ofReal
    have h7' := tablesHoldStrong_of_rows_aux_card 7 (max C 1) (Real.log p.N) _ hC1 hL hGpos
    calc (7 : ℝ) * (max C 1 * Real.log p.N ^ max C 1 *
        (B.sigma κ * envScale p R j s * Layer.lamPow p m) *
            p.N ^ (-(2 * p.β)))
        = ((7 : ℕ) : ℝ) * (max C 1 * Real.log p.N ^ max C 1 *
            (B.sigma κ * envScale p R j s *
              Layer.lamPow p m * p.N ^ (-(2 * p.β)))) := by push_cast; ring
      _ ≤ ((7 + 1) * max C 1) * Real.log p.N ^ ((7 + 1) * max C 1) *
            (B.sigma κ * envScale p R j s * Layer.lamPow p m * p.N ^ (-(2 * p.β))) := by
              exact_mod_cast h7'
      _ ≤ (17 * max C 1) * Real.log p.N ^ (17 * max C 1) *
            (B.sigma κ * envScale p R j s * Layer.lamPow p m * p.N ^ (-(2 * p.β))) := by
          apply mul_le_mul_of_nonneg_right _ hGpos
          have ha : (7 + 1) * max C 1 ≤ 17 * max C 1 := by nlinarith
          exact mul_le_mul ha (Real.rpow_le_rpow_of_exponent_le hL ha)
            (Real.rpow_pos_of_pos hL0 _).le (by nlinarith)
      _ = 17 * max C 1 * Real.log p.N ^ (17 * max C 1) * B.sigma κ * envScale p R j s *
          Layer.lamPow p m *
            p.N ^ (-(2 * p.β)) := by ring
  · rw [hresΩ]
    refine (Analysis.cnorm_sum_le m Finset.univ (fun r x ↦ (srcΩ r).g l q s x)
      (fun r _ ↦ hsΩ r l q)).trans ?_
    refine (Finset.sum_le_sum fun r _ ↦ hΩ r).trans ?_
    rw [Finset.sum_const, hcardΩ, nsmul_eq_mul]
    have hνl : 0 ≤ B.nu κ p.N * l := mul_nonneg hν (Nat.cast_nonneg l)
    rw [show ((16 : ℕ) : ℝ≥0∞) = ENNReal.ofReal (16 : ℝ) by simp,
        ← ENNReal.ofReal_mul (by norm_num)]
    apply ENNReal.ofReal_le_ofReal
    calc (16 : ℝ) * (B.nu κ p.N * l * (max C 1 * Real.log p.N ^ max C 1 *
            (B.sigma κ * envScale p R j s * Layer.lamPow p m) * p.N ^ (-(2 * p.β))))
        = B.nu κ p.N * l * (((16 : ℕ) : ℝ) * (max C 1 * Real.log p.N ^ max C 1 *
            (B.sigma κ * envScale p R j s *
              Layer.lamPow p m * p.N ^ (-(2 * p.β))))) := by push_cast; ring
      _ ≤ B.nu κ p.N * l * (((16 + 1) * max C 1) * Real.log p.N ^ ((16 + 1) * max C 1) *
            (B.sigma κ * envScale p R j s * Layer.lamPow p m * p.N ^ (-(2 * p.β)))) := by
          exact mul_le_mul_of_nonneg_left (by exact_mod_cast h7) hνl
      _ = B.nu κ p.N * l * (17 * max C 1 * Real.log p.N ^ (17 * max C 1) * B.sigma κ *
          envScale p R j s *
            Layer.lamPow p m * p.N ^ (-(2 * p.β))) := by ring_nf

/-- The strong tables hold for recipe layers. -/
theorem tablesHoldStrong_of_rows (g : RingGeom) (Pr : Layer.Profiles) (β Cg : ℝ) :
    TablesHoldStrong β Cg (IsRecipeLayer g Pr Cg) := by
  obtain ⟨Nthr₀, hrows⟩ := tables_rows_ring g Pr β Cg
  refine ⟨max Nthr₀ 3, fun m j hj C₀ ↦ ?_⟩
  obtain ⟨C, hC⟩ := hrows m j hj C₀
  refine ⟨17 * max C 1, fun p hp hN L hgood hIH hjM hEnv s hs l q ↦ ?_⟩
  obtain ⟨κ', B', R, K, Nprev, CR', T, hRec, hL⟩ := hgood
  subst hL
  have hN₀ : Nthr₀ ≤ p.N := (le_max_left _ _).trans hN
  have hN3 : (3 : ℝ) ≤ p.N := (le_max_right _ _).trans hN
  have hN1 : (1 : ℝ) ≤ p.N := by linarith
  have hL1 : 1 ≤ Real.log p.N := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    have := Real.exp_one_lt_d9
    linarith
  obtain ⟨hTΓ, hTΩ, hE⟩ := hC p hp hN₀ R K Nprev hRec hIH.amp hjM hEnv s hs
  have hσ : 0 ≤ B'.sigma κ' := hIH.gauge.2.2.2.2.1
  have h𝔤 : 0 ≤ envScale p R j s := by
    unfold envScale
    have h1 : 0 ≤ R.growth s := (hIH.amp s hs).1
    have h2 : 0 ≤ p.thetaSeed := by
      unfold Layer.LayerParams.thetaSeed
      exact (Real.rpow_pos_of_pos (by linarith) _).le
    exact mul_nonneg (mul_nonneg h1 h2) (Real.rpow_pos_of_pos (by linarith) _).le
  have hν : 0 ≤ B'.nu κ' p.N := by
    change 0 ≤ p.N * Real.sqrt (κ' / B'.Aflat)
    exact mul_nonneg (by linarith) (Real.sqrt_nonneg _)
  obtain ⟨hsΓ', hsΩ'⟩ := src_rows_smooth_ring Pr β Cg p hp R K Nprev hRec j hj s hs
  have hsΓ : ∀ (r : RowGamma) (l : ℕ) (q : Fin 2),
      ContDiff ℝ m ((Def46r.srcGamma B' R p.N (pieceFam Pr p R Nprev j) j r).g l q s) :=
    fun r l q ↦ (hsΓ' r l q).of_le (by exact_mod_cast le_top)
  have hsΩ : ∀ (r : RowOmega) (l : ℕ) (q : Fin 2),
      ContDiff ℝ m ((Def46r.srcOmega B' R p.N (pieceFam Pr p R Nprev j) j r).g l q s) :=
    fun r l q ↦ (hsΩ' r l q).of_le (by exact_mod_cast le_top)
  have hcore := tablesHoldStrong_of_rows_aux_sum p R C j m s _ _ _ _ hL1 hN1 hσ h𝔤 hν
      hsΓ hsΩ hTΓ hTΩ hE
  have eΓ : ((recipeLayer Pr p R Nprev CR' T).H j).th.g l q s =
      fun x ↦ -(Def46r.FtG B' R p.N (pieceFam Pr p R Nprev j) j).g l q s x := rfl
  have eΩ : ((recipeLayer Pr p R Nprev CR' T).H j).om.g l q s =
      fun x ↦ -(Layer.trigToOm (Def46r.FtOTrig B' R p.N (pieceFam Pr p R Nprev j) j)).g l q s
        x := rfl
  constructor
  · rw [eΓ, Evolution.reg_neg_size_aux]
    exact (hcore l q).1
  · rw [eΩ, Evolution.reg_neg_size_aux]
    by_cases hq : q = 0
    · have e0 : (Layer.trigToOm (Def46r.FtOTrig B' R p.N (pieceFam Pr p R Nprev j) j)).g l q s =
          (Def46r.FtOTrig B' R p.N (pieceFam Pr p R Nprev j) j).g l 1 s := by
        funext x; simp [Layer.trigToOm, hq]
      rw [e0]
      exact (hcore l 1).2
    · have e1 : (Layer.trigToOm (Def46r.FtOTrig B' R p.N (pieceFam Pr p R Nprev j) j)).g l q s =
          fun x ↦ -(Def46r.FtOTrig B' R p.N (pieceFam Pr p R Nprev j) j).g l 0 s x := by
        funext x; simp [Layer.trigToOm, hq]
      rw [e1, Evolution.reg_neg_size_aux]
      exact (hcore l 0).2

/-- A recipe layer satisfies the ring iteration hypotheses `RingIterHyp`, given the recipe
hypotheses and the amplitude bound. -/
theorem recipe_iterHyp (Pr : Layer.Profiles) (β Cg : ℝ) (hCg : 0 ≤ Cg) :
    ∀ (p : Layer.LayerParams), p.β = β →
      ∀ {κ : ℝ} {g : RingGeom} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B)
      (K : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K Nprev Cg → AmpBound p R →
      RingIterHyp (recipeLayer Pr p R Nprev K.CR' K.Tera) Cg := by
  intro p hβ κ g B R K Nprev hH hA
  have hG := hH.gauge
  have hwf := hH.wf
  have htIn : B.tIn ∈ Icc B.tIn B.τ := left_mem_Icc.2 hwf.tIn_lt.le
  have hN : 0 < p.N := p.N_pos
  have hσ := sigma_le_gauge p R K Nprev Cg hCg hH
  have hsm := piece_jointSmooth_ring Pr β Cg p hβ R K Nprev hH
  have hsupp := s_pot_6_aux55 Pr p R K Nprev Cg hH
  obtain ⟨had, hbd, hmu⟩ := hH.coefSmooth
  refine
    { duh := recipeLayer_duh Pr p R Nprev K.CR' K.Tera
      srcSmooth := ?_
      srcSupp := fun j hj l q s hs ↦ ⟨(hsupp j hj s hs l q).1, (hsupp j hj s hs l q).2.1⟩
      deform := hH.deform
      flowInv := s_pot_6_aux53 R hwf
      one_le_γ := ?_
      seed_nonneg := Real.rpow_nonneg hN.le _
      prop := fun s hs t ht ↦ hH.propagator s hs t ⟨le_trans hs.1 ht.1, ht.2⟩ ht.1
      propCont := s_pot_6_aux54 R had.continuousOn hbd.continuousOn hmu.continuousOn
      flowCont := s_pot_6_aux52 R hwf
      era := hH.eraLength
      exp_le_N := hG.N_ge
      gauge := ⟨hG.gammaStar, hG.CR', hσ.2, hG.Tera, hσ.1, K.Tera_pos.le⟩
      amp := hA }
  · intro j hj l q
    obtain ⟨-, -, hθ, hω⟩ := hsm j hj l q
    exact ⟨hθ.neg, hω.neg⟩
  · have h1 := hH.deform B.tIn htIn B.tIn htIn
    rwa [R.flow.init B.tIn htIn, ContinuousLinearMap.norm_id] at h1

/-- The envelope bound is monotone in its constant. -/
theorem envBound_recipe_ring_s_unq_1_aux_mono {g : RingGeom} (Z : ℕ → Layer.Pres2)
    (p : Layer.LayerParams) (κ : ℝ)
    (B : NodeBackground g) (R : NodeRecipeKin κ p.M B) (C C' : ℝ) (i m : ℕ) (t : ℝ)
    (h : EnvBoundAt Z p κ B R C i m t) (hCC : C ≤ C') (hC' : 0 ≤ C') (hlog : 1 ≤ Real.log p.N)
    (henv : 0 ≤ envScale p R i t) (hν : 0 ≤ B.nu κ p.N) : EnvBoundAt Z p κ B R C' i m t := by
  have hlog0 : 0 ≤ Real.log p.N := zero_le_one.trans hlog
  have hlam : 0 ≤ Layer.lamPow p m := by
    unfold Layer.lamPow
    exact Real.rpow_nonneg (Real.exp_pos _).le _
  have hCC' : C * Real.log p.N ^ C ≤ C' * Real.log p.N ^ C' := by
    rcases le_or_gt C 0 with hc | _
    · exact le_trans (mul_nonpos_of_nonpos_of_nonneg hc (Real.rpow_nonneg hlog0 _)) (by positivity)
    · exact mul_le_mul hCC (Real.rpow_le_rpow_of_exponent_le hlog hCC)
          (Real.rpow_nonneg hlog0 _) hC'
  have hkey : C * Real.log p.N ^ C * envScale p R i t * Layer.lamPow p m ≤
      C' * Real.log p.N ^ C' * envScale p R i t * Layer.lamPow p m :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCC' henv) hlam
  intro l q
  obtain ⟨h1, h2⟩ := h l q
  refine ⟨h1.trans (ENNReal.ofReal_le_ofReal hkey), h2.trans (ENNReal.ofReal_le_ofReal ?_)⟩
  exact mul_le_mul_of_nonneg_left hkey (mul_nonneg hν (Nat.cast_nonneg l))

/-- Envelope bounds for the recipe on the ring: past a threshold in `N`, every piece `j ≤ M + 1`
satisfies `EnvBoundAt` at every order and time. -/
theorem envBound_recipe_ring (g : RingGeom) (Pr : Layer.Profiles) (β Cg : ℝ) (hCg : 0 ≤ Cg) :
    ∃ Nthr : ℝ, ∀ (m j : ℕ), 1 ≤ j → ∃ C : ℝ, ∀ (p : Layer.LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K Nprev Cg → AmpBound p R → j ≤ p.M + 1 →
      ∀ t ∈ Icc B.tIn B.τ, EnvBoundAt (pieces Pr p R Nprev) p κ B R C j m t := by
  obtain ⟨N₁, h₁⟩ := exists_envBoundAt_srcBoundAt_ring β Cg (IsRecipeLayer g Pr Cg)
      (baseHolds_of_seed g Pr β Cg)
    (tablesHold_of_rows g Pr β Cg)
  obtain ⟨N₂, h₂⟩ := exists_envBoundAt_succ_ring β Cg (IsRecipeLayer g Pr Cg)
      (baseHolds_of_seed g Pr β Cg)
    (tablesHold_of_rows g Pr β Cg)
  refine ⟨max N₁ N₂, fun m j hj ↦ ?_⟩
  obtain ⟨C₁, hC₁⟩ := h₁ m j hj
  rcases Nat.lt_or_ge j 2 with hj1 | hj2
  · refine ⟨C₁, fun p hp hN κ B R K Nprev hH hA _ t ht ↦ ?_⟩
    have hM1 : 1 ≤ p.M := by
      unfold Layer.LayerParams.M
      exact Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by have := p.β_pos; positivity)).ne'
    have hjM' : j ≤ p.M := by omega
    exact (hC₁ p hp (le_trans (le_max_left _ _) hN) (recipeLayer Pr p R Nprev K.CR' K.Tera)
      ⟨κ, B, R, K, Nprev, K.CR', K.Tera, hH, rfl⟩
        (recipe_iterHyp Pr β Cg hCg p hp R K Nprev hH hA) hjM' t ht).1
  · obtain ⟨C₂, hC₂⟩ := h₂ m (j - 1) (by omega)
    refine ⟨max (max C₁ C₂) 0, fun p hp hN κ B R K Nprev hH hA hjM t ht ↦ ?_⟩
    have hIH := recipe_iterHyp Pr β Cg hCg p hp R K Nprev hH hA
    have hgood : IsRecipeLayer g Pr Cg p (recipeLayer Pr p R Nprev K.CR' K.Tera) :=
      ⟨κ, B, R, K, Nprev, K.CR', K.Tera, hH, rfl⟩
    have hNpos : 0 < p.N := p.N_pos
    have hlog : 1 ≤ Real.log p.N := hH.gauge.one_le_log_N
    have henv : 0 ≤ envScale p R j t := by
      unfold envScale
      have h0 := (hA t ht).1
      have : 0 ≤ p.thetaSeed := p.thetaSeed_pos.le
      exact mul_nonneg (mul_nonneg h0 this) (Real.rpow_nonneg hNpos.le _)
    have hν : 0 ≤ B.nu κ p.N := by
      show 0 ≤ Layer.Background.nu B.toBackground κ p.N
      unfold Layer.Background.nu; exact mul_nonneg hNpos.le (Real.sqrt_nonneg _)
    rcases Nat.lt_or_ge p.M j with hlt | hle
    · have hjeq : j - 1 = p.M := by omega
      have h := hC₂ p hp (le_trans (le_max_right _ _) hN)
          (recipeLayer Pr p R Nprev K.CR' K.Tera) hgood hIH
        (by omega) t ht
      have hj' : j - 1 + 1 = j := by omega
      rw [hj'] at h
      exact envBound_recipe_ring_s_unq_1_aux_mono _ p κ B R C₂ _ j m t h
        ((le_max_right _ _).trans (le_max_left _ _)) (le_max_right _ _) hlog henv hν
    · have h := (hC₁ p hp (le_trans (le_max_left _ _) hN)
          (recipeLayer Pr p R Nprev K.CR' K.Tera) hgood hIH
        hle t ht).1
      exact envBound_recipe_ring_s_unq_1_aux_mono _ p κ B R C₁ _ j m t h
        ((le_max_left _ _).trans (le_max_left _ _)) (le_max_right _ _) hlog henv hν

/-- Envelope and source bounds for the recipe on the ring: past a threshold in `N`, every piece
`j ≤ M` and its source satisfy `EnvBoundAt` and `SrcBoundAt`. -/
theorem srcBound_recipe_ring (g : RingGeom) (Pr : Layer.Profiles) (β Cg : ℝ) (hCg : 0 ≤ Cg) :
    ∃ Nthr : ℝ, ∀ (m j : ℕ), 1 ≤ j → ∃ C : ℝ, ∀ (p : Layer.LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K Nprev Cg → AmpBound p R → j ≤ p.M →
      ∀ t ∈ Icc B.tIn B.τ,
        EnvBoundAt (pieces Pr p R Nprev) p κ B R C j m t ∧
        SrcBoundAt (recipeH Pr p R Nprev) p κ B R C j m t := by
  obtain ⟨Nthr, h⟩ := exists_envBoundAt_srcBoundAt_ring β Cg (IsRecipeLayer g Pr Cg)
      (baseHolds_of_seed g Pr β Cg)
    (tablesHold_of_rows g Pr β Cg)
  refine ⟨Nthr, fun m j hj ↦ ?_⟩
  obtain ⟨C, hC⟩ := h m j hj
  refine ⟨C, fun p hp hN κ B R K Nprev hH hA hjM t ht ↦ ?_⟩
  exact hC p hp hN (recipeLayer Pr p R Nprev K.CR' K.Tera) ⟨κ, B, R, K, Nprev,
      K.CR', K.Tera, hH, rfl⟩
    (recipe_iterHyp Pr β Cg hCg p hp R K Nprev hH hA) hjM t ht

/-- Remark 4.70 for the recipe: for orders `m ≤ 1` and `2 ≤ j ≤ M + 1`, piece `j` satisfies the
envelope bound of piece `j - 1` with the extra factor `N ^ (-2β)`. -/
theorem cnorm_recipe_piece_le_prev_envScale_ring (g : RingGeom) (Pr : Layer.Profiles) (β Cg : ℝ)
    (hCg : 0 ≤ Cg) :
    ∃ Nthr : ℝ, ∀ (m j : ℕ), m ≤ 1 → 2 ≤ j → ∃ C : ℝ, ∀ (p : Layer.LayerParams), p.β =
      β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K Nprev Cg → AmpBound p R → j ≤ p.M + 1 →
      ∀ t ∈ Icc B.tIn B.τ, ∀ (l : ℕ) (q : Fin 2),
        Analysis.cnorm m ((piece Pr p R Nprev j).th.g l q t) ≤
          ENNReal.ofReal (C * Real.log p.N ^ C * envScale p R (j - 1) t *
            Layer.lamPow p m * p.N ^ (-(2 * p.β))) ∧
        Analysis.cnorm m ((piece Pr p R Nprev j).om.g l q t) ≤
          ENNReal.ofReal (B.nu κ p.N * l * (C * Real.log p.N ^ C * envScale p R (j - 1) t *
            Layer.lamPow p m * p.N ^ (-(2 * p.β)))) := by
  obtain ⟨Nthr, h⟩ := cnorm_piece_le_prev_envScale_ring β Cg (IsRecipeLayer g Pr Cg)
      (baseHolds_of_seed g Pr β Cg)
    (tablesHold_of_rows g Pr β Cg) (tablesHoldStrong_of_rows g Pr β Cg)
  refine ⟨Nthr, fun m j hm hj ↦ ?_⟩
  obtain ⟨C, hC⟩ := h m j hm hj
  refine ⟨C, fun p hp hN κ B R K Nprev hH hA hjM t ht l q ↦ ?_⟩
  have hgood : IsRecipeLayer g Pr Cg p (recipeLayer Pr p R Nprev K.CR' K.Tera) :=
    ⟨κ, B, R, K, Nprev, K.CR', K.Tera, hH, rfl⟩
  have hI := recipe_iterHyp Pr β Cg hCg p hp R K Nprev hH hA
  exact hC p hp hN (recipeLayer Pr p R Nprev K.CR' K.Tera) hgood hI hjM t ht l q

end Layer
end Ring
end EulerBlowup
