/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Analysis.CNorm.SumProd

public import BoussinesqBlowup.Original.Layer.TimeRates.Pieces.FrozenQuadRows.Frozen

/-!
# Time rows of the vorticity quadratic row

Bounds the time derivatives of the quadratic row of the vorticity error (`timeRows_rowOm_quad`), the
time version of `exists_cnorm_ftOm_quad_le`. The quadratic vorticity interaction of a piece is
bounded by a generic product bound (`timeRows_rowOm_quad_auxCore`) and the constants are collected
by `timeRows_rowOm_quad_auxArith` and `timeRows_rowOm_quad_auxGauge`. The frozen wave row is in
`BoussinesqBlowup.Layer.TimeRates.Pieces.FrozenQuadRows.Frozen`.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff ENNReal NNReal
namespace BoussinesqBlowup
namespace Layer

/-- Time rows of the quadratic vorticity interaction `quadOm` of piece `j`, from the generic product
bound `hq` (the shape of `timeRows_quad_pres` with constants `Cq` and `eq` and harmonics up to
`Lb = 2^j`). If the vorticity coefficients of pieces `1` to `j` on harmonic `l'` have envelope time
rows `ν l' W i n t`, every coefficient of `quadOm` is jointly smooth and its `n`-th time derivative
is at most `Cq (γ* + CX + Ξ₀)^eq (Lb + 1)³ / N λ^(m + 1)` times the sum of the two double phase
convolutions of piece `j` against pieces `1` to `j` and of pieces `1` to `j - 1` against piece `j`,
in `C^m`. -/
private theorem timeRows_rowOm_quad_auxCore (Pr : Profiles) {κ : ℝ} {B : Background}
    (p : LayerParams)
    (R : RecipeKin κ p.M B) (K : S4Const) (Nprev : ℝ) (jm m j : ℕ) (hj : 1 ≤ j) (hab : B.tIn < B.τ)
    (Cq : ℝ) (hCq0 : 0 ≤ Cq) (eq : ℕ) (Lb : ℕ) (hLb : Lb = 2 ^ j)
    (hq : ∀ {a b : ℝ}, a < b → ∀ (Xt : ℝ → R2 → ℝ) (γ CX ℓ' Ξ₀ μ Θ : ℝ),
      (∀ t ∈ Icc a b, PhaseHyp (Xt t) p.M γ CX ℓ') → PhaseTimeRows (Icc a b) Xt (2 * ℓ') jm Ξ₀ μ Θ →
      ∀ (N : ℝ), 1 ≤ N → ∀ (P Q : Analysis.Pres) (G1 G2 : ℕ → ℝ → ℝ) (lam : ℝ),
      (∀ i t, 0 ≤ G1 i t) → (∀ i t, 0 ≤ G2 i t) → μ ≤ lam → P.L ≤ Lb → Q.L ≤ Lb →
      (∀ (s : Fin 2) (t : ℝ), P.g 0 s t = fun _ ↦ 0) →
      (∀ (s : Fin 2) (t : ℝ), Q.g 0 s t = fun _ ↦ 0) →
      (∀ l : ℕ, 1 ≤ l → l ≤ P.L → ∀ s : Fin 2,
          EnvTimeRows (Icc a b) (P.g l s) ℓ' (fun i t ↦ G1 i t * l) lam (N * l) jm
            (m + 2 * p.M + 2)) →
      (∀ l : ℕ, 1 ≤ l → l ≤ Q.L → ∀ s : Fin 2,
          EnvTimeRows (Icc a b) (Q.g l s) ℓ' G2 lam (N * l) jm (m + 2 * p.M + 2)) →
      ∀ (l : ℕ) (s : Fin 2),
        EnvSmooth (Icc a b)
          ((Analysis.Pres.dot (fun q ↦ uMpres p.M Xt N P q) (fun q ↦ presGrad Xt N q Q)).g l s) ∧
        ∀ n ≤ jm, ∀ t ∈ Icc a b,
          Analysis.cnorm m (fun x ↦ iteratedDerivWithin n
              (fun s' ↦
                (Analysis.Pres.dot (fun q ↦ uMpres p.M Xt N P q)
                  (fun q ↦ presGrad Xt N q Q)).g l s s'
                x) (Icc a b) t) ≤
            ENNReal.ofReal (Cq * (γ + CX + Ξ₀) ^ eq *
              (phaseConv2 G1 G2 (μ * Θ) n t * ((Lb : ℝ) + 1) ^ 3 / N * lam ^ (m + 1))))
    {ℓ' lam Ξ₀ μ Θ : ℝ} (hPh : ∀ t ∈ Icc B.tIn B.τ, PhaseHyp (R.X t) p.M p.gammaStar K.CX ℓ')
    (hPT : PhaseTimeRows (Icc B.tIn B.τ) R.X (2 * ℓ') jm Ξ₀ μ Θ) (hN1 : 1 ≤ p.N) (hμ : μ ≤ lam)
    (hν0 : 0 ≤ B.nu κ p.N) (W : ℕ → ℕ → ℝ → ℝ) (hW0 : ∀ i n t, 0 ≤ W i n t)
    (hEω : ∀ i, 1 ≤ i → i ≤ j → ∀ l' : ℕ, 1 ≤ l' → ∀ q : Fin 2,
      EnvTimeRows (Icc B.tIn B.τ) ((piece Pr p R Nprev i).om.g l' q) ℓ' (fun n t ↦
        B.nu κ p.N * l' * W i n t) lam
        (p.N * l') jm (m + 2 * p.M + 2))
    (l : ℕ) (s : Fin 2) :
    EnvSmooth (Icc B.tIn B.τ) ((Def46.quadOm R p.N (pieceFam Pr p R Nprev j) j).g l s) ∧
    ∀ n ≤ jm, ∀ t ∈ Icc B.tIn B.τ,
      Analysis.cnorm m (fun x ↦ iteratedDerivWithin n
          (fun s' ↦ (Def46.quadOm R p.N (pieceFam Pr p R Nprev j) j).g l s s' x)
            (Icc B.tIn B.τ) t) ≤
        ENNReal.ofReal (Cq * (p.gammaStar + K.CX + Ξ₀) ^ eq *
          (((Lb : ℝ) + 1) ^ 3 / p.N * lam ^ (m + 1)) *
          (phaseConv2 (fun n t ↦ B.nu κ p.N * W j n t)
              (fun n t ↦ ∑ i ∈ Finset.range j, B.nu κ p.N * Lb * W (i + 1) n t) (μ * Θ) n t +
           phaseConv2 (fun n t ↦ ∑ i ∈ Finset.range (j - 1), B.nu κ p.N * W (i + 1) n t)
              (fun n t ↦ B.nu κ p.N * Lb * W j n t) (μ * Θ) n t)) := by
  have hU : UniqueDiffOn ℝ (Icc B.tIn B.τ) := uniqueDiffOn_Icc hab
  set Z := pieceFam Pr p R Nprev j
  have hZj : Z j = piece Pr p R Nprev j := (pieceFam_stable Pr p R Nprev j j).1 le_rfl
  have hZi : ∀ i, i ≤ j → Z i = piece Pr p R Nprev i :=
    fun i hi ↦ (pieceFam_stable Pr p R Nprev j i).1 hi
  have hZz : ∀ i, j < i → Z i = Pres2.zero := fun i hi ↦ (pieceFam_stable Pr p R Nprev j i).2 hi
  set ν := B.nu κ p.N
  set D1 := Analysis.Pres.dot (fun q ↦ uMpres p.M R.X p.N (Z j).om q)
    (fun q ↦ presGrad R.X p.N q (omToTrig (Def46.sumTo Z j).om))
  set D2 := Analysis.Pres.dot (fun q ↦ uMpres p.M R.X p.N (Def46.sumTo Z (j - 1)).om q)
    (fun q ↦ presGrad R.X p.N q (omToTrig (Z j).om))
  have hquad : (Def46.quadOm R p.N Z j).g l s = fun t x ↦ D1.coef l s t x + D2.coef l s t x := rfl
  have hRef : ∀ l' : ℕ, 1 ≤ l' → EnvTimeRows (Icc B.tIn B.τ) ((piece Pr p R Nprev j).om.g l' 0) ℓ'
      (fun n t ↦ ν * l' * W j n t) lam (p.N * l') jm (m + 2 * p.M + 2) :=
        fun l' hl' ↦ hEω j hj le_rfl l' hl' 0
  have hbandsF : ∀ i, (Z (i + 1)).th.L ≤ 2 ^ (i + 1) ∧ (Z (i + 1)).om.L ≤ 2 ^ (i + 1) := by
    intro i
    by_cases hi : i + 1 ≤ j
    · rw [hZi (i + 1) hi]
      obtain ⟨h1, h2, -⟩ := piece_bands Pr p R Nprev (i + 1) (by omega)
      exact ⟨h1, h2⟩
    · rw [hZz (i + 1) (by omega)]; exact ⟨Nat.zero_le _, Nat.zero_le _⟩
  have hLP1 : (Z j).om.L ≤ Lb := by rw [hZj, hLb]; exact (piece_bands Pr p R Nprev j hj).2.1
  have hLS : ∀ n, n ≤ j → (Def46.sumTo Z n).om.L ≤ Lb := by
    intro n hn
    exact (piece_bands_auxLsum hbandsF n).2.trans
        (by rw [hLb]; exact Nat.pow_le_pow_right (by norm_num) hn)
  have hB0piece : ∀ i (q : Fin 2) (t : ℝ), (Z (i + 1)).om.g 0 q t = fun _ ↦ 0 := by
    intro i q t
    by_cases hi : i + 1 ≤ j
    · rw [hZi (i + 1) hi]; exact (piece_bands Pr p R Nprev (i + 1) (by omega)).2.2.2.2.2.1 q t
    · rw [hZz (i + 1) (by omega)]; rfl
  have hB0j : ∀ (q : Fin 2) (t : ℝ), (Z j).om.g 0 q t = fun _ ↦ 0 := by
    intro q t; rw [hZj]; exact (piece_bands Pr p R Nprev j hj).2.2.2.2.2.1 q t
  have hB0S : ∀ n (q : Fin 2) (t : ℝ), (Def46.sumTo Z n).om.g 0 q t = fun _ ↦ 0 :=
    fun n q t ↦ pres2_sum_om_harmonic_zero (fun i ↦ Z (i + 1)) t (fun i s ↦ hB0piece i s t) n q
  have hB0T : ∀ (S : Analysis.Pres), (∀ (q : Fin 2) (t : ℝ), S.g 0 q t = fun _ ↦ 0) →
      ∀ (q : Fin 2) (t : ℝ), (omToTrig S).g 0 q t = fun _ ↦ 0 := by
    intro S h q t
    funext x
    by_cases hq0 : q = 0
    · simp [omToTrig, hq0, congrFun (h 1 t) x]
    · simp [omToTrig, hq0, congrFun (h 0 t) x]
  have hEF : ∀ i (l' : ℕ), 1 ≤ l' → ∀ q : Fin 2,
      EnvTimeRows (Icc B.tIn B.τ) ((Z (i + 1)).om.g l' q) ℓ' (fun n t ↦ ν * l' * W (i + 1) n t)
        lam (p.N * l') jm
        (m + 2 * p.M + 2) := by
    intro i l' hl' q
    by_cases hi : i + 1 ≤ j
    · rw [hZi (i + 1) hi]; exact hEω (i + 1) (by omega) hi l' hl' q
    · rw [hZz (i + 1) (by omega)]
      exact timeRows_rowOm_quad_auxTmono (timeRows_rowOm_quad_auxTzero (hRef l' hl'))
        (fun n _ t _ ↦ by have := hW0 (i + 1) n t; positivity) le_rfl
  have hP1 : ∀ l' : ℕ, 1 ≤ l' → l' ≤ (Z j).om.L → ∀ q : Fin 2,
      EnvTimeRows (Icc B.tIn B.τ) ((Z j).om.g l' q) ℓ' (fun n t ↦ ν * W j n t * l')
        lam (p.N * l') jm
        (m + 2 * p.M + 2) := by grind
  have hQ1 : ∀ l' : ℕ, 1 ≤ l' → l' ≤ (omToTrig (Def46.sumTo Z j).om).L → ∀ q : Fin 2,
      EnvTimeRows (Icc B.tIn B.τ) ((omToTrig (Def46.sumTo Z j).om).g l' q) ℓ'
        (fun n t ↦ ∑ i ∈ Finset.range j, ν * Lb * W (i + 1) n t) lam (p.N * l') jm
          (m + 2 * p.M + 2) := by
    intro l' hl' hl'L q
    have hl'Lb : (l' : ℝ) ≤ Lb := by exact_mod_cast (le_trans hl'L (hLS j le_rfl))
    refine timeRows_rowOm_quad_auxTomTrig _ l' (fun q' ↦ ?_) q
    have hsum := timeRows_rowOm_quad_auxTsum hab (fun i ↦ Z (i + 1)) l' q' (fun i ↦ fun n t ↦
        ν * l' * W (i + 1) n t)
      (hRef l' hl') (fun i ↦ hEF i l' hl' q') j
    refine timeRows_rowOm_quad_auxTmono hsum (fun n _ t _ ↦ Finset.sum_le_sum fun i _ ↦ ?_) le_rfl
    have := hW0 (i + 1) n t
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hl'Lb hν0) this
  have hP2 : ∀ l' : ℕ, 1 ≤ l' → l' ≤ (Def46.sumTo Z (j - 1)).om.L → ∀ q : Fin 2,
      EnvTimeRows (Icc B.tIn B.τ) ((Def46.sumTo Z (j - 1)).om.g l' q) ℓ'
        (fun n t ↦ (∑ i ∈ Finset.range (j - 1), ν * W (i + 1) n t) * l') lam (p.N * l') jm
          (m + 2 * p.M + 2) := by
    intro l' hl' _ q
    have hsum := timeRows_rowOm_quad_auxTsum hab (fun i ↦ Z (i + 1)) l' q (fun i ↦ fun n t ↦
        ν * l' * W (i + 1) n t)
      (hRef l' hl') (fun i ↦ hEF i l' hl' q) (j - 1)
    refine timeRows_rowOm_quad_auxTmono hsum (fun n _ t _ ↦ le_of_eq ?_) le_rfl
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hQ2 : ∀ l' : ℕ, 1 ≤ l' → l' ≤ (omToTrig (Z j).om).L → ∀ q : Fin 2,
      EnvTimeRows (Icc B.tIn B.τ) ((omToTrig (Z j).om).g l' q) ℓ' (fun n t ↦ ν * Lb * W j n t)
        lam (p.N * l') jm
        (m + 2 * p.M + 2) := by
    intro l' hl' hl'L q
    have hl'Lb : (l' : ℝ) ≤ Lb := by exact_mod_cast (le_trans hl'L hLP1)
    refine timeRows_rowOm_quad_auxTomTrig _ l' (fun q' ↦ ?_) q
    rw [hZj]
    refine timeRows_rowOm_quad_auxTmono (hEω j hj le_rfl l' hl' q') (fun n _ t _ ↦ ?_) le_rfl
    have := hW0 j n t
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hl'Lb hν0) this
  have hG1 : ∀ n t, 0 ≤ ν * W j n t := fun n t ↦ mul_nonneg hν0 (hW0 j n t)
  have hG2 : ∀ n t, 0 ≤ ∑ i ∈ Finset.range j, ν * Lb * W (i + 1) n t :=
    fun n t ↦ Finset.sum_nonneg fun i _ ↦ by have := hW0 (i + 1) n t; positivity
  have hG1' : ∀ n t, 0 ≤ ∑ i ∈ Finset.range (j - 1), ν * W (i + 1) n t :=
    fun n t ↦ Finset.sum_nonneg fun i _ ↦ mul_nonneg hν0 (hW0 (i + 1) n t)
  have hG2' : ∀ n t, 0 ≤ ν * Lb * W j n t := fun n t ↦ by have := hW0 j n t; positivity
  obtain ⟨hs1, hb1⟩ := hq hab R.X p.gammaStar K.CX ℓ' Ξ₀ μ Θ hPh hPT p.N hN1 (Z j).om
    (omToTrig (Def46.sumTo Z j).om) _ _ lam hG1 hG2 hμ hLP1 (hLS j le_rfl) hB0j
      (hB0T _ (hB0S j)) hP1 hQ1 l s
  obtain ⟨hs2, hb2⟩ := hq hab R.X p.gammaStar K.CX ℓ' Ξ₀ μ Θ hPh hPT p.N hN1
      (Def46.sumTo Z (j - 1)).om
    (omToTrig (Z j).om) _ _ lam hG1' hG2' hμ (hLS (j - 1) (by omega)) hLP1 (hB0S (j - 1))
      (hB0T _ hB0j) hP2 hQ2 l s
  have hc1 := timeRows_rowOm_quad_auxTcoefRow D1 l s hs1
  have hc2 := timeRows_rowOm_quad_auxTcoefRow D2 l s hs2
  rw [hquad]
  refine ⟨hc1.1.add hc2.1, fun n hn t ht ↦ ?_⟩
  set Φ : ℝ := Cq * (p.gammaStar + K.CX + Ξ₀) ^ eq *
      (((Lb : ℝ) + 1) ^ 3 / p.N * lam ^ (m + 1)) with hΦ
  set pc1 := phaseConv2 (fun n t ↦ ν * W j n t) (fun n t ↦ ∑ i ∈ Finset.range j,
      ν * Lb * W (i + 1) n t) (μ * Θ) n t
    with hpc1
  set pc2 := phaseConv2 (fun n t ↦ ∑ i ∈ Finset.range (j - 1), ν * W (i + 1) n t)
      (fun n t ↦ ν * Lb * W j n t)
    (μ * Θ) n t with hpc2
  have hγ1 : 1 ≤ p.gammaStar := (hPh t ht).one_le_γ
  have hCX := (hPh t ht).CX_pos
  have hΞ₀ : 1 ≤ Ξ₀ := hPT.2.1
  have hμΘ0 : 0 ≤ μ * Θ := by have := hPT.2.2.1; have := hPT.2.2.2.1; nlinarith
  have hlam0 : 0 ≤ lam := by linarith [hPT.2.2.1]
  have hΦ0 : 0 ≤ Φ := by simp only [hΦ]; positivity
  have hpc1_0 : 0 ≤ pc1 := by
    simp only [hpc1, phaseConv2]
    exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun i' _ ↦
      mul_nonneg (mul_nonneg (hG1 _ _) (hG2 _ _)) (pow_nonneg hμΘ0 _)
  have hpc2_0 : 0 ≤ pc2 := by
    simp only [hpc2, phaseConv2]
    exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun i' _ ↦
      mul_nonneg (mul_nonneg (hG1' _ _) (hG2' _ _)) (pow_nonneg hμΘ0 _)
  have h1 := hc1.2 n m t (Φ * pc1) (mul_nonneg hΦ0 hpc1_0) ((hb1 n hn t ht).trans (le_of_eq (by
    congr 1; simp only [hΦ, hpc1]; ring)))
  have h2 := hc2.2 n m t (Φ * pc2) (mul_nonneg hΦ0 hpc2_0) ((hb2 n hn t ht).trans (le_of_eq (by
    congr 1; simp only [hΦ, hpc2]; ring)))
  have e :
      (fun x ↦ iteratedDerivWithin n (fun s' ↦
        D1.coef l s s' x + D2.coef l s s' x) (Icc B.tIn B.τ) t) =
      fun x ↦ iteratedDerivWithin n (fun s' ↦ D1.coef l s s' x) (Icc B.tIn B.τ) t +
        iteratedDerivWithin n (fun s' ↦ D2.coef l s s' x) (Icc B.tIn B.τ) t := by
    funext x
    exact iteratedDerivWithin_fun_add ht hU
      (((timeRows_mul_fun_aux_tslice hab _ hc1.1 x) t ht).of_le (by exact_mod_cast le_top))
      (((timeRows_mul_fun_aux_tslice hab _ hc2.1 x) t ht).of_le (by exact_mod_cast le_top))
  rw [e]
  calc Analysis.cnorm m (fun x ↦
      iteratedDerivWithin n (fun s' ↦ D1.coef l s s' x) (Icc B.tIn B.τ) t +
          iteratedDerivWithin n (fun s' ↦ D2.coef l s s' x) (Icc B.tIn B.τ) t)
      ≤ Analysis.cnorm m (fun x ↦
        iteratedDerivWithin n (fun s' ↦ D1.coef l s s' x) (Icc B.tIn B.τ) t) +
        Analysis.cnorm m (fun x ↦ iteratedDerivWithin n
          (fun s' ↦ D2.coef l s s' x) (Icc B.tIn B.τ) t) :=
        Analysis.cnorm_add_le ((timeRows_mul_fun_aux_xsmooth hab _ hc1.1 n t ht).of_le
          (by exact_mod_cast le_top))
          ((timeRows_mul_fun_aux_xsmooth hab _ hc2.1 n t ht).of_le (by exact_mod_cast le_top))
    _ ≤ ENNReal.ofReal (Φ * pc1) + ENNReal.ofReal (Φ * pc2) := add_le_add h1 h2
    _ = ENNReal.ofReal (Φ * (pc1 + pc2)) := by
        rw [← ENNReal.ofReal_add (mul_nonneg hΦ0 hpc1_0) (mul_nonneg hΦ0 hpc2_0)]; ring_nf

/-- The arithmetic that turns the bound of `timeRows_rowOm_quad_auxCore`, with the double phase
convolutions bounded by `timeRows_rowOm_quad_auxPc2`, into the final shape
`ν l C (log N)^C Lr^n E lamPow N^(-1 + 3β)` of `timeRows_rowOm_quad`. -/
private theorem timeRows_rowOm_quad_auxArith
    (ν N Lg E SE lam1k lamn lamkn Lr Lb ir Cq gsum Ahat ρ₀ cg cr
    Cg' C l N1 N2 N3 Kc : ℝ)
    (eq n : ℕ)
    (hN : 0 < N) (hLg : 1 ≤ Lg) (hν0 : 0 ≤ ν) (hE : 0 ≤ E) (hSE : 0 ≤ SE)
    (hlamkn : 0 ≤ lamkn) (hLr : 0 ≤ Lr)
    (hLb : 0 ≤ Lb) (hir : 0 ≤ ir) (hCq : 0 ≤ Cq) (hρ₀ : 0 ≤ ρ₀) (hcg : 0 ≤ cg)
    (hcr : 0 ≤ cr) (hl : 1 ≤ l) (hN1 : 0 ≤ N1) (hN2 : 0 ≤ N2)
    (hνN : ν / N ≤ Lg ^ Cg') (hgs : gsum ^ eq ≤ cg ^ eq * Lg ^ (2 * Cg' * eq))
    (hρ : ρ₀ ^ n ≤ cr ^ n * Lg ^ (3 * Cg' * n)) (hSEle : SE ≤ ir * (2 * N1))
    (hlam : lam1k * lamn = lamkn * N2)
    (hN3 : N2 * N1 = N3) (hKc : Kc = 2 * Cq * (Lb + 1) ^ 3 * ((n : ℝ) + 1) ^ 2 * Lb * Ahat ^ 2)
    (hC1 : Kc * cg ^ eq * cr ^ n * 2 * ir ≤ C)
    (hC2 : 2 * Cg' * eq + 3 * Cg' * n + Cg' + 2 * Ahat ≤ C) (hC0 : 0 ≤ C) :
    Cq * gsum ^ eq * ((Lb + 1) ^ 3 / N * lam1k) *
        (2 * ((n : ℝ) + 1) ^ 2 * ((ν * Ahat * Lg ^ Ahat * E) * (ν * Lb * Ahat * Lg ^ Ahat * SE) *
          ρ₀ ^ n * Lr ^ n * lamn)) ≤
      ν * l * (C * Lg ^ C * Lr ^ n * E * lamkn * N3) := by
  have hLgpos : 0 < Lg := by linarith
  have hrp : ∀ x : ℝ, 0 ≤ Lg ^ x := fun x ↦ Real.rpow_nonneg hLgpos.le x
  have hKc0 : 0 ≤ Kc := by rw [hKc]; positivity
  have e1 : Cq * gsum ^ eq * ((Lb + 1) ^ 3 / N * lam1k) *
        (2 * ((n : ℝ) + 1) ^ 2 * ((ν * Ahat * Lg ^ Ahat * E) * (ν * Lb * Ahat * Lg ^ Ahat * SE) *
          ρ₀ ^ n * Lr ^ n * lamn)) =
      ν *
        (Kc *
          (gsum ^ eq *
            (ρ₀ ^ n *
              ((ν / N) * (SE * ((lam1k * lamn) * (Lg ^ Ahat * Lg ^ Ahat * (Lr ^ n * E)))))))) := by
    grind
  rw [e1]
  have step :
      ν *
      (Kc *
        (gsum ^ eq *
          (ρ₀ ^ n *
            ((ν / N) * (SE * ((lam1k * lamn) * (Lg ^ Ahat * Lg ^ Ahat * (Lr ^ n * E)))))))) ≤
      ν * (Kc * ((cg ^ eq * Lg ^ (2 * Cg' * eq)) * ((cr ^ n * Lg ^ (3 * Cg' * n)) *
        (Lg ^ Cg' * ((ir * (2 * N1)) *
          ((lamkn * N2) * (Lg ^ Ahat * Lg ^ Ahat * (Lr ^ n * E)))))))) := by
    have := hrp Ahat; have := hrp Cg'; have := hrp (2 * Cg' * eq); have := hrp (3 * Cg' * n)
    have : 0 ≤ ν / N := div_nonneg hν0 hN.le
    rw [hlam]
    gcongr
  refine step.trans ?_
  have hLg_tot : Lg ^ (2 * Cg' * eq) * Lg ^ (3 * Cg' * n) * Lg ^ Cg' * (Lg ^ Ahat * Lg ^ Ahat) ≤
      Lg ^ C := by
    rw [← Real.rpow_add hLgpos, ← Real.rpow_add hLgpos, ← Real.rpow_add hLgpos,
        ← Real.rpow_add hLgpos]
    exact Real.rpow_le_rpow_of_exponent_le hLg (by linarith)
  have hLg_tot0 : 0 ≤ Lg ^ (2 * Cg' * eq) * Lg ^ (3 * Cg' * n) * Lg ^ Cg' *
      (Lg ^ Ahat * Lg ^ Ahat) := by
    positivity
  calc ν * (Kc * ((cg ^ eq * Lg ^ (2 * Cg' * eq)) * ((cr ^ n * Lg ^ (3 * Cg' * n)) *
        (Lg ^ Cg' * ((ir * (2 * N1)) * ((lamkn * N2) * (Lg ^ Ahat * Lg ^ Ahat * (Lr ^ n * E))))))))
      = ν * 1 * ((Kc * cg ^ eq * cr ^ n * 2 * ir) *
          (Lg ^ (2 * Cg' * eq) * Lg ^ (3 * Cg' * n) * Lg ^ Cg' * (Lg ^ Ahat * Lg ^ Ahat)) * Lr ^ n *
            E * lamkn * (N2 * N1)) := by
        linarith
    _ ≤ ν * l * (C * Lg ^ C * Lr ^ n * E * lamkn * N3) := by
        rw [hN3]
        have hN30 : 0 ≤ N3 := by rw [← hN3]; positivity
        apply mul_le_mul (mul_le_mul_of_nonneg_left hl hν0) _ (by positivity) (by positivity)
        apply mul_le_mul_of_nonneg_right _ hN30
        apply mul_le_mul_of_nonneg_right _ hlamkn
        apply mul_le_mul_of_nonneg_right _ hE
        apply mul_le_mul_of_nonneg_right _ (pow_nonneg hLr n)
        exact mul_le_mul hC1 hLg_tot hLg_tot0 hC0

/-- Gauge arithmetic for the quadratic row: `P r (L + P²) ≤ 2 r g³ Lr`, `2 r g³ ≥ 1` and
`γ + CX + cα (1 + g²) ≤ (2 + 2 cα) g²` when `P`, `γ` and `CX` are at most the gauge `g` and
`L ≤ Lr`. -/
theorem timeRows_rowOm_quad_auxGauge (g P L Lr γ CX cα r : ℝ) (hg1 : 1 ≤ g) (hP1 : 1 ≤ P)
    (hPg : P ≤ g) (hL1 : 1 ≤ L)
    (hLLr : L ≤ Lr) (hγg : γ ≤ g) (hCXg : CX ≤ g) (hcα : 1 ≤ cα) (hr1 : 1 ≤ r) :
    P * (r * (L + P ^ 2)) ≤ (2 * r * g ^ 3) * Lr ∧ 1 ≤ 2 * r * g ^ 3 ∧
    γ + CX + cα * (1 + |g ^ 2|) ≤ (2 + 2 * cα) * g ^ 2 := by
  have hg0 : 0 ≤ g := by linarith
  have hP0 : 0 ≤ P := by linarith
  have hr0 : 0 ≤ r := by linarith
  have hg2 : 1 ≤ g ^ 2 := one_le_pow₀ hg1
  have hg3 : 1 ≤ g ^ 3 := one_le_pow₀ hg1
  have hP2 : P ^ 2 ≤ g ^ 2 := pow_le_pow_left₀ hP0 hPg 2
  refine ⟨?_, ?_, ?_⟩
  · have h1 : L + P ^ 2 ≤ 2 * g ^ 2 * Lr := by nlinarith
    calc P * (r * (L + P ^ 2)) ≤ g * (r * (2 * g ^ 2 * Lr)) :=
          mul_le_mul hPg (mul_le_mul_of_nonneg_left h1 hr0) (by positivity) hg0
      _ = (2 * r * g ^ 3) * Lr := by ring
  · have : 1 ≤ r * g ^ 3 := one_le_mul_of_one_le_of_one_le hr1 hg3
    linarith
  · rw [abs_of_nonneg (by positivity)]
    have hgg : g ≤ g ^ 2 := by nlinarith
    have hc0 : 0 ≤ cα := by linarith
    have : cα * (1 + g ^ 2) ≤ cα * (2 * g ^ 2) := mul_le_mul_of_nonneg_left (by linarith) hc0
    linarith

/-- Time rows of the quadratic row of the vorticity error, the time version of
`exists_cnorm_ftOm_quad_le`. Under the hypotheses of `timeRows_rowTh_frozen` (time envelope bounds
of pieces `1` to `i` with rate `L + bbar σ`), every coefficient of `FtOm_quad` of piece `i` on
harmonic `l` is jointly smooth, and its `n`-th time derivative is at most
`ν l C (log N)^C (L + bbar σ)^n envScale_i(t) N^(2β(k + n)) N^(-1 + 3β)` in `C^k`. -/
theorem timeRows_rowOm_quad (Pr : Profiles) (β Cg : ℝ) :
    ∃ Nthr : ℝ, ∀ (i n k : ℕ), 1 ≤ i → ∀ (C₀ : ℝ), ∃ C : ℝ, ∀ (p : LayerParams), p.β =
      β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : Background} (R : RecipeKin κ p.M B) (K : S4Const) (Nprev : ℝ),
      GaugeHyp κ p B K Nprev Cg → S4Hyp R p K → AmpBound p R →
      ∀ (j : ℕ) (L : ℝ), BgTimeData κ p B K j L → Nprev ≤ L → n ≤ j →
      ∀ (bbar : ℝ), 0 ≤ bbar → (∀ a ≤ j, ∀ s ∈ Icc B.tIn B.τ,
        ‖iteratedDerivWithin a (fun s ↦ ampGen (aCoef B R.Xt s) (bCoef R.Xt s)) (Icc B.tIn B.τ) s‖ ≤
          bbar * L ^ a) →
      i ≤ p.M →
      (∀ (i' : ℕ), 1 ≤ i' → i' ≤ i → ∀ n' ≤ n, ∀ k' ≤ k + 2 * p.M + 3, ∀ t ∈ Icc B.tIn B.τ,
        EnvTimeBoundAt Pr p R Nprev (fun _ ↦ C₀) (L + bbar * B.sigma κ) i' n' k' t) →
      ∀ (l : ℕ) (s : Fin 2),
        EnvSmooth (Icc B.tIn B.τ) ((Def46.FtOm_quad R p.N (pieceFam Pr p R Nprev i) i).g l s) ∧
        ∀ t ∈ Icc B.tIn B.τ,
          Analysis.cnorm k (fun x ↦ iteratedDerivWithin n
              (fun s' ↦ (Def46.FtOm_quad R p.N (pieceFam Pr p R Nprev i) i).g l s s' x)
                (Icc B.tIn B.τ) t) ≤
            ENNReal.ofReal (B.nu κ p.N * l *
              (C * Real.log p.N ^ C * (L + bbar * B.sigma κ) ^ n * envScale p R i t *
              lamPow p (k + n) * p.N ^ (-1 + 3 * p.β))) := by
  by_cases hβ0 : 0 < β
  swap
  · exact ⟨0, fun i n k _ C₀ ↦ ⟨0, fun p hβ ↦ absurd (hβ ▸ p.β_pos) hβ0⟩⟩
  obtain ⟨Nφ, hNφ⟩ := phaseHyp_of_gaugeHyp β Cg
  obtain ⟨cα, hcα1, Nα, hNα⟩ := timeRows_phaseFactors β Cg
  obtain ⟨Nb, hbr⟩ := envTimeRows_of_envTimeBound Pr β Cg
  obtain ⟨Nμ, hNμ⟩ := polylog_absorb 1 |Cg| (2 * β) (by positivity)
  obtain ⟨M₀, hM₀⟩ : ∃ M₀ : ℕ, M₀ = Nat.ceil (1 / β ^ 2) := ⟨_, rfl⟩
  refine ⟨max (max Nφ Nα) (max Nb Nμ), fun i n k hi C₀ ↦ ?_⟩
  obtain ⟨Lb, hLb⟩ : ∃ Lb : ℕ, Lb = 2 ^ i := ⟨_, rfl⟩
  choose Cq hCq0 eq hq using fun Mt ↦ timeRows_quad_pres n k Mt Lb
  obtain ⟨Ahat, hAhat⟩ : ∃ Ahat : ℝ, Ahat = ((k + 2 * M₀ + 2 + 1 : ℕ) : ℝ) * |C₀| := ⟨_, rfl⟩
  have hAhat0 : 0 ≤ Ahat := by rw [hAhat]; positivity
  obtain ⟨Kc, hKc⟩ : ∃ Kc : ℝ, Kc = 2 * Cq M₀ * ((Lb : ℝ) + 1) ^ 3 * ((n : ℝ) + 1) ^ 2 * Lb *
      Ahat ^ 2 := ⟨_, rfl⟩
  obtain ⟨cg, hcg⟩ : ∃ cg : ℝ, cg = 2 + 2 * cα := ⟨_, rfl⟩
  obtain ⟨cr, hcr⟩ : ∃ cr : ℝ, cr = 2 * rowG cα (n + 1) := ⟨_, rfl⟩
  have hcg0 : 0 ≤ cg := by rw [hcg]; linarith
  have hrowG1 : 1 ≤ rowG cα (n + 1) := by unfold rowG; exact one_le_pow₀ hcα1
  have hcr0 : 0 ≤ cr := by rw [hcr]; linarith
  have hKc0 : 0 ≤ Kc := by rw [hKc]; have := hCq0 M₀; positivity
  obtain ⟨C, hCdef⟩ : ∃ C : ℝ, C = Kc * cg ^ (eq M₀) * cr ^ n * 2 * i +
      (2 * |Cg| * (eq M₀) + 3 * |Cg| * n + |Cg| + 2 * Ahat) + 1 :=
    ⟨_, rfl⟩
  have hCpos1 : 0 ≤ Kc * cg ^ (eq M₀) * cr ^ n * 2 * i := by positivity
  have hCpos2 : 0 ≤ 2 * |Cg| * (eq M₀) + 3 * |Cg| * n + |Cg| + 2 * Ahat := by positivity
  have hC0 : 0 ≤ C := by rw [hCdef]; positivity
  have hC1 : Kc * cg ^ (eq M₀) * cr ^ n * 2 * i ≤ C := by rw [hCdef]; linarith
  have hC2 : 2 * |Cg| * (eq M₀) + 3 * |Cg| * n + |Cg| + 2 * Ahat ≤ C := by rw [hCdef]; linarith
  refine ⟨C, ?_⟩
  intro p hβ hN κ B R K Nprev hG hS hA j L hBT _ hnj bbar hbbar _ _ hEnv l s
  have hNφ' : Nφ ≤ p.N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hNα' : Nα ≤ p.N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hNb' : Nb ≤ p.N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN
  have hNμ' : Nμ ≤ p.N := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN
  obtain ⟨hNpos, hlog, hgpos, hg1⟩ := gauge_basic_bounds p hG
  have hN1 : 1 ≤ p.N := le_trans (by have := Real.add_one_le_exp (1 : ℝ); linarith) hG.N_ge
  have hMeq : p.M = M₀ := by rw [hM₀]; unfold LayerParams.M; rw [hβ]
  have hwf := hS.wf
  have hab : B.tIn < B.τ := hwf.tIn_lt
  have hL1 : 1 ≤ L := K.P_one.trans hBT.P_le
  have hσ0 : 0 ≤ B.sigma κ := Real.sqrt_nonneg _
  have hLr1 : 1 ≤ L + bbar * B.sigma κ := by have := mul_nonneg hbbar hσ0; linarith
  have hLr0 : 0 ≤ L + bbar * B.sigma κ := by linarith
  have hLLr : L ≤ L + bbar * B.sigma κ := by have := mul_nonneg hbbar hσ0; linarith
  obtain ⟨hk0, hk1, _⟩ := hG.kappa
  obtain ⟨hA1, _⟩ := hG.Aflat
  have hν : B.nu κ p.N = p.N * Real.sqrt (κ / B.Aflat) := rfl
  have hνpos : 0 < B.nu κ p.N := by cas
  have hth : 0 < p.thetaSeed := p.thetaSeed_pos
  have henv : ∀ (i' : ℕ), ∀ t ∈ Icc B.tIn B.τ, 0 ≤ envScale p R i' t := fun i' t ht ↦ by
    unfold envScale
    exact mul_nonneg (mul_nonneg (hA t ht).1 hth.le) (Real.rpow_nonneg hNpos.le _)
  have hLgpos : 0 < Real.log p.N := by linarith
  have hrp : ∀ x : ℝ, 0 ≤ Real.log p.N ^ x := fun x ↦ Real.rpow_nonneg hLgpos.le x
  have hgauge : p.gauge Cg = Real.log p.N ^ Cg := rfl
  have hgabs : p.gauge Cg ≤ Real.log p.N ^ |Cg| := by
    rw [hgauge]; exact Real.rpow_le_rpow_of_exponent_le hlog (le_abs_self _)
  have hlam0 : ∀ m, 0 ≤ lamPow p m := fun m ↦ by unfold lamPow; positivity
  have hlam : ∀ m m' : ℕ, m ≤ m' → lamPow p m ≤ lamPow p m' := fun m m' h ↦ by
    unfold lamPow
    refine Real.rpow_le_rpow_of_exponent_le hN1 ?_
    have : (m : ℝ) ≤ m' := by exact_mod_cast h
    exact mul_le_mul_of_nonneg_left this (by have := p.β_pos; positivity)
  have hlamadd : ∀ m m' : ℕ, lamPow p m * lamPow p m' ≤ lamPow p (m + m') := fun m m' ↦ by
    unfold lamPow
    rw [← Real.rpow_add hNpos]
    refine le_of_eq ?_
    congr 1; push_cast; ring
  rcases Nat.eq_zero_or_pos l with hl0 | hlpos
  · subst hl0
    have hz : (Def46.FtOm_quad R p.N (pieceFam Pr p R Nprev i) i).g 0 s = fun _ _ ↦ (0 : ℝ) := by
      rfl
    rw [hz]
    exact ⟨contDiffOn_const, fun t _ ↦ timeRows_neg_Ppos_aux_zero _ _ _ _ _⟩
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast hlpos
  have hcoef : (Def46.FtOm_quad R p.N (pieceFam Pr p R Nprev i) i).g l s =
      (Def46.quadOm R p.N (pieceFam Pr p R Nprev i) i).g l s := by
    funext t x; simp [Def46.FtOm_quad, Analysis.Pres.Ppos, hlpos.ne']
  rw [hcoef]
  have hPh : ∀ t ∈ Icc B.tIn B.τ, PhaseHyp (R.X t) p.M p.gammaStar K.CX (p.gammaStar * p.ell) :=
    fun t ht ↦ hNφ p hβ hNφ' R K Nprev hG hS t ht
  have hBTn : BgTimeData κ p B K n L := bgTimeData_mono hBT hnj
  have hPT' := hNα p hβ hNα' R K Nprev hG hS hA n L hBTn (p.gauge Cg ^ 2)
      (Xt_le_gauge p R K hS hG) hL1
  have hPT : PhaseTimeRows (Icc B.tIn B.τ) R.X (2 * (p.gammaStar * p.ell)) n
      (cα * (1 + |p.gauge Cg ^ 2|)) K.P
      (rowG cα (n + 1) * (L + K.P ^ 2)) :=
    ⟨hPT'.1, hPT'.2.1, hPT'.2.2.1, hPT'.2.2.2.1, fun n' h1 h2 ↦
      hPT'.2.2.2.2 n' h1 (h2.trans (Nat.le_succ n))⟩
  have hμ : K.P ≤ p.N ^ (2 * p.β) := by
    refine hG.P.trans (hgabs.trans ?_)
    have := hNμ p.N hNμ'
    rw [one_mul, ← hβ] at this
    exact this
  obtain ⟨W, hW⟩ : ∃ W : ℕ → ℕ → ℝ → ℝ, W = fun i' n' t ↦
      Ahat * Real.log p.N ^ Ahat * (L + bbar * B.sigma κ) ^ n' * max (envScale p R i' t) 0 *
        lamPow p n' := ⟨_, rfl⟩
  have hW0 : ∀ i' n' t, 0 ≤ W i' n' t := fun i' n' t ↦ by
    have := hrp Ahat; have := hlam0 n'; have : 0 ≤ max (envScale p R i' t) 0 := le_max_right _ _
    rw [hW]; positivity
  have hmonoC : ∀ (i' n' k' : ℕ), ∀ t ∈ Icc B.tIn B.τ,
      EnvTimeBoundAt Pr p R Nprev (fun _ ↦ C₀) (L + bbar * B.sigma κ) i' n' k' t →
      EnvTimeBoundAt Pr p R Nprev (fun _ ↦ |C₀|) (L + bbar * B.sigma κ) i' n' k' t := by
    intro i' n' k' t ht h l' q
    obtain ⟨h1, h2⟩ := h l' q
    have hkey : C₀ * Real.log p.N ^ C₀ ≤ |C₀| * Real.log p.N ^ |C₀| := by
      calc C₀ * Real.log p.N ^ C₀ ≤
            |C₀| * Real.log p.N ^ C₀ := mul_le_mul_of_nonneg_right (le_abs_self _) (hrp _)
        _ ≤ |C₀| * Real.log p.N ^ |C₀| :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le hlog (le_abs_self _)) (abs_nonneg _)
    have hmul : C₀ * Real.log p.N ^ C₀ * (L + bbar * B.sigma κ) ^ n' * envScale p R i' t *
        lamPow p (k' + n') ≤
        |C₀| * Real.log p.N ^ |C₀| * (L + bbar * B.sigma κ) ^ n' * envScale p R i' t *
            lamPow p (k' + n') := by
      have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hkey (pow_nonneg hLr0 n')) (henv i' t ht)) (hlam0 (k' + n'))
      simpa [mul_assoc] using this
    exact ⟨h1.trans (ENNReal.ofReal_le_ofReal hmul),
      h2.trans (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_left hmul (mul_nonneg hνpos.le (Nat.cast_nonneg _))))⟩
  have hEω : ∀ i', 1 ≤ i' → i' ≤ i → ∀ l' : ℕ, 1 ≤ l' → ∀ q : Fin 2,
      EnvTimeRows (Icc B.tIn B.τ) ((piece Pr p R Nprev i').om.g l' q) (p.gammaStar * p.ell)
        (fun n' t ↦ B.nu κ p.N * l' * W i' n' t) (p.N ^ (2 * p.β)) (p.N * l') n
          (k + 2 * p.M + 2) := by
    intro i' hi'1 hi'i l' hl' q
    have hB : ∀ n' ≤ n, ∀ k' ≤ k + 2 * p.M + 2, ∀ t ∈ Icc B.tIn B.τ,
        EnvTimeBoundAt Pr p R Nprev (fun _ ↦ |C₀|) (L + bbar * B.sigma κ) i' n' k' t :=
      fun n' hn' k' hk' t ht ↦ hmonoC i' n' k' t ht (hEnv i' hi'1 hi'i n' hn' k' (by omega) t ht)
    have h :=
      (hbr p hβ hNb' R K Nprev hG hS hA (fun _ ↦ |C₀|) (L + bbar * B.sigma κ) i' n
          (k + 2 * p.M + 2) hi'1
      (fun _ ↦ abs_nonneg _) hLr0 hB l' hl' q).2
    refine timeRows_rowOm_quad_auxTmono h (fun n' _ t ht ↦ le_of_eq ?_) le_rfl
    simp only [hW, Finset.sum_const, Finset.card_range, max_eq_left (henv i' t ht)]
    rw [hAhat, ← hMeq]
    push_cast
    ring_nf
  have hcore := timeRows_rowOm_quad_auxCore Pr p R K Nprev n k i hi hab (Cq p.M) (hCq0 p.M) (eq p.M)
      Lb hLb (hq p.M)
    hPh hPT hN1 hμ hνpos.le W hW0 hEω l s
  refine ⟨hcore.1, fun t ht ↦ ?_⟩
  refine (hcore.2 n le_rfl t ht).trans (ENNReal.ofReal_le_ofReal ?_)
  obtain ⟨SE, hSE⟩ : ∃ SE : ℝ, SE = ∑ i' ∈ Finset.range i, max (envScale p R (i' + 1) t) 0 :=
    ⟨_, rfl⟩
  obtain ⟨SE', hSE'⟩ : ∃ SE' : ℝ, SE' = ∑ i' ∈ Finset.range (i - 1),
      max (envScale p R (i' + 1) t) 0 := ⟨_, rfl⟩
  have hSE0 : 0 ≤ SE := by rw [hSE]; exact Finset.sum_nonneg fun _ _ ↦ le_max_right _ _
  have hSE'0 : 0 ≤ SE' := by rw [hSE']; exact Finset.sum_nonneg fun _ _ ↦ le_max_right _ _
  have hSE'le : SE' ≤ SE := by
    rw [hSE, hSE']
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
        (fun _ _ _ ↦ le_max_right _ _)
  obtain ⟨a1, ha1⟩ : ∃ a1 : ℝ, a1 = B.nu κ p.N * Ahat * Real.log p.N ^ Ahat * envScale p R i t :=
    ⟨_, rfl⟩
  obtain ⟨a2, ha2⟩ : ∃ a2 : ℝ, a2 = B.nu κ p.N * Lb * Ahat * Real.log p.N ^ Ahat * SE := ⟨_, rfl⟩
  have ha10 : 0 ≤ a1 := by have := hrp Ahat; have := henv i t ht; rw [ha1]; positivity
  have ha20 : 0 ≤ a2 := by have := hrp Ahat; rw [ha2]; positivity
  obtain ⟨ρ₀, hρ₀⟩ : ∃ ρ₀ : ℝ, ρ₀ = 2 * rowG cα (n + 1) * p.gauge Cg ^ 3 := ⟨_, rfl⟩
  have hP1 : 1 ≤ K.P := K.P_one
  have hρ0 : 0 ≤ K.P * (rowG cα (n + 1) * (L + K.P ^ 2)) := by positivity
  obtain ⟨hρle, hρ₀1, hgsumG⟩ :=
    timeRows_rowOm_quad_auxGauge (p.gauge Cg) K.P L (L + bbar * B.sigma κ) p.gammaStar K.CX cα
    (rowG cα (n + 1)) hg1 hP1 hG.P hL1 hLLr hG.gammaStar hG.CX hcα1 hrowG1
  rw [← hρ₀] at hρle hρ₀1
  have hpc1 := timeRows_rowOm_quad_auxPc2 (fun n' t ↦ B.nu κ p.N * W i n' t)
    (fun n' t ↦ ∑ i' ∈ Finset.range i, B.nu κ p.N * Lb * W (i' + 1) n' t)
      (K.P * (rowG cα (n + 1) * (L + K.P ^ 2))) ρ₀
    (L + bbar * B.sigma κ) a1 a2 (lamPow p) n t hρ0 hρle hρ₀1 hLr1 ha10 ha20 hlam0 hlam hlamadd
    (fun n' ↦ Finset.sum_nonneg fun i' _ ↦ by have := hW0 (i' + 1) n' t; positivity)
    (fun n' _ ↦ le_of_eq (by simp only [hW, ha1, max_eq_left (henv i t ht)]; ring))
    (fun n' _ ↦ le_of_eq (by
      simp only [hW, ha2, hSE, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i' _ ↦ by ring))
  have hpc2 := timeRows_rowOm_quad_auxPc2 (fun n' t ↦ ∑ i' ∈ Finset.range (i - 1),
      B.nu κ p.N * W (i' + 1) n' t)
    (fun n' t ↦ B.nu κ p.N * Lb * W i n' t) (K.P * (rowG cα (n + 1) * (L + K.P ^ 2))) ρ₀
      (L + bbar * B.sigma κ)
    (B.nu κ p.N * Ahat * Real.log p.N ^ Ahat * SE') (B.nu κ p.N * Lb * Ahat * Real.log p.N ^
      Ahat * envScale p R i t)
    (lamPow p) n t hρ0 hρle hρ₀1 hLr1 (by have := hrp Ahat; positivity)
    (by have := hrp Ahat; have := henv i t ht; positivity) hlam0 hlam hlamadd
    (fun n' ↦ by have := hW0 i n' t; positivity)
    (fun n' _ ↦ le_of_eq (by
      simp only [hW, hSE', Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i' _ ↦ by ring))
    (fun n' _ ↦ le_of_eq (by simp only [hW, max_eq_left (henv i t ht)]; ring))
  have hprod : (B.nu κ p.N * Ahat * Real.log p.N ^ Ahat * SE') *
      (B.nu κ p.N * Lb * Ahat * Real.log p.N ^ Ahat * envScale p R i t) ≤ a1 * a2 := by
    have := hrp Ahat; have := henv i t ht
    rw [ha1, ha2]
    calc (B.nu κ p.N * Ahat * Real.log p.N ^ Ahat * SE') * (B.nu κ p.N * Lb * Ahat * Real.log p.N ^
        Ahat * envScale p R i t)
        = (B.nu κ p.N * Ahat * Real.log p.N ^ Ahat * envScale p R i t) *
            (B.nu κ p.N * Lb * Ahat * Real.log p.N ^ Ahat * SE') := by ring
      _ ≤ (B.nu κ p.N * Ahat * Real.log p.N ^ Ahat * envScale p R i t) *
            (B.nu κ p.N * Lb * Ahat * Real.log p.N ^ Ahat * SE) := by gcongr
  have hsum : phaseConv2 (fun n' t ↦ B.nu κ p.N * W i n' t)
        (fun n' t ↦ ∑ i' ∈ Finset.range i, B.nu κ p.N * Lb * W (i' + 1) n' t)
        (K.P * (rowG cα (n + 1) * (L + K.P ^ 2))) n t +
      phaseConv2 (fun n' t ↦ ∑ i' ∈ Finset.range (i - 1), B.nu κ p.N * W (i' + 1) n' t)
        (fun n' t ↦ B.nu κ p.N * Lb * W i n' t) (K.P * (rowG cα (n + 1) * (L + K.P ^ 2))) n t ≤
      2 * ((n : ℝ) + 1) ^ 2 * (a1 * a2 * ρ₀ ^ n * (L + bbar * B.sigma κ) ^ n * lamPow p n) := by
    have h3 : ((n : ℝ) + 1) ^ 2 * ((B.nu κ p.N * Ahat * Real.log p.N ^ Ahat * SE') *
        (B.nu κ p.N * Lb * Ahat * Real.log p.N ^ Ahat * envScale p R i t) * ρ₀ ^ n *
          (L + bbar * B.sigma κ) ^ n *
          lamPow p n) ≤ ((n : ℝ) + 1) ^ 2 * (a1 * a2 * ρ₀ ^ n * (L + bbar * B.sigma κ) ^ n *
            lamPow p n) := by
      have := hlam0 n; have : 0 ≤ ρ₀ := by linarith
      gcongr
    linarith
  have hγ1 := (hPh t ht).one_le_γ
  have hCX := (hPh t ht).CX_pos
  have hgsum0 : 0 ≤ p.gammaStar + K.CX + cα * (1 + |p.gauge Cg ^ 2|) := by positivity
  have hΦ0 : 0 ≤ Cq p.M * (p.gammaStar + K.CX + cα * (1 + |p.gauge Cg ^ 2|)) ^ eq p.M *
      (((Lb : ℝ) + 1) ^ 3 / p.N * (p.N ^ (2 * p.β)) ^ (k + 1)) := by
    have := hCq0 p.M
    have : 0 ≤ p.N ^ (2 * p.β) := Real.rpow_nonneg hNpos.le _
    positivity
  refine (mul_le_mul_of_nonneg_left hsum hΦ0).trans ?_
  have hCqe : Cq p.M = Cq M₀ ∧ eq p.M = eq M₀ := by rw [hMeq]; exact ⟨rfl, rfl⟩
  rw [hCqe.1, hCqe.2]
  have hEi : ∀ i', 1 ≤ i' → envScale p R i' t ≤ 2 * p.N ^ (-1 + p.β) := by
    intro i' hi'
    have h1 : p.N ^ (-(2 * p.β * ((i' : ℝ) - 1))) ≤ 1 := by
      apply Real.rpow_le_one_of_one_le_of_nonpos hN1
      have : (1 : ℝ) ≤ i' := by exact_mod_cast hi'
      have h2 : 0 ≤ 2 * p.β * ((i' : ℝ) - 1) :=
        mul_nonneg (by have := p.β_pos; positivity) (by linarith)
      linarith
    unfold envScale
    calc R.growth t * p.thetaSeed * p.N ^ (-(2 * p.β * ((i' : ℝ) - 1)))
        ≤ R.growth t * p.thetaSeed * 1 :=
          mul_le_mul_of_nonneg_left h1 (mul_nonneg (hA t ht).1 hth.le)
      _ ≤ 2 * p.thetaPark := by rw [mul_one]; exact (hA t ht).2
      _ = 2 * p.N ^ (-1 + p.β) := rfl
  have hSEle : SE ≤ (i : ℝ) * (2 * p.N ^ (-1 + p.β)) := by
    rw [hSE]
    calc ∑ i' ∈ Finset.range i, max (envScale p R (i' + 1) t) 0 ≤ ∑ _i ∈ Finset.range i,
          2 * p.N ^ (-1 + p.β) :=
          Finset.sum_le_sum fun i' _ ↦ by
            rw [max_eq_left (henv _ t ht)]; exact hEi (i' + 1) (by omega)
      _ = (i : ℝ) * (2 * p.N ^ (-1 + p.β)) := by simp
  have hνN : B.nu κ p.N / p.N ≤ Real.log p.N ^ |Cg| := by
    have e : p.N * Real.sqrt (κ / B.Aflat) / p.N = Real.sqrt (κ / B.Aflat) := by field_simp
    rw [hν, e]
    exact (sqrt_div_le_of_le hk0 hA1 hk1 hg1).trans hgabs
  have hgsum : p.gammaStar + K.CX + cα * (1 + |p.gauge Cg ^ 2|) ≤
      cg * (Real.log p.N ^ |Cg|) ^ 2 := by
    rw [hcg]
    exact hgsumG.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hgpos.le hgabs 2) (by linarith))
  have hgs : (p.gammaStar + K.CX + cα * (1 + |p.gauge Cg ^ 2|)) ^ eq M₀ ≤
      cg ^ eq M₀ * Real.log p.N ^ (2 * |Cg| * eq M₀) := by
    calc (p.gammaStar + K.CX + cα * (1 + |p.gauge Cg ^ 2|)) ^ eq M₀ ≤
          (cg * (Real.log p.N ^ |Cg|) ^ 2) ^ eq M₀ :=
          pow_le_pow_left₀ hgsum0 hgsum _
      _ = cg ^ eq M₀ * Real.log p.N ^ (2 * |Cg| * eq M₀) := by
          rw [mul_pow, ← Real.rpow_mul_natCast hLgpos.le, ← Real.rpow_mul_natCast hLgpos.le]
          congr 2; push_cast; ring
  have hρ₀b : ρ₀ ^ n ≤ cr ^ n * Real.log p.N ^ (3 * |Cg| * n) := by
    calc ρ₀ ^ n = cr ^ n * (p.gauge Cg ^ 3) ^ n := by rw [hρ₀, hcr, mul_pow]
      _ ≤ cr ^ n * ((Real.log p.N ^ |Cg|) ^ 3) ^ n :=
          mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ hgpos.le hgabs 3) n)
            (pow_nonneg hcr0 n)
      _ = cr ^ n * Real.log p.N ^ (3 * |Cg| * n) := by
          rw [← Real.rpow_mul_natCast hLgpos.le, ← Real.rpow_mul_natCast hLgpos.le]
          congr 2; push_cast; ring
  have hlamk : (p.N ^ (2 * p.β)) ^ (k + 1) * lamPow p n = lamPow p (k + n) * p.N ^ (2 * p.β) := by
    unfold lamPow
    rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le, ← Real.rpow_add hNpos, ← Real.rpow_add hNpos]
    congr 1; push_cast; ring
  have hNrel : p.N ^ (2 * p.β) * p.N ^ (-1 + p.β) = p.N ^ (-1 + 3 * p.β) := by
    rw [← Real.rpow_add hNpos]; ring_nf
  have harith := timeRows_rowOm_quad_auxArith (B.nu κ p.N) p.N (Real.log p.N) (envScale p R i t) SE
    ((p.N ^ (2 * p.β)) ^ (k + 1)) (lamPow p n) (lamPow p (k + n))
      (L + bbar * B.sigma κ) Lb i (Cq M₀)
    (p.gammaStar + K.CX + cα * (1 + |p.gauge Cg ^ 2|)) Ahat ρ₀ cg cr |Cg| C l
    (p.N ^ (-1 + p.β)) (p.N ^ (2 * p.β)) (p.N ^ (-1 + 3 * p.β)) Kc (eq M₀) n
    hNpos hlog hνpos.le (henv i t ht) hSE0 (hlam0 _) hLr0 (Nat.cast_nonneg _)
      (Nat.cast_nonneg _) (hCq0 M₀)
    (by linarith) hcg0 hcr0 hl1 (Real.rpow_nonneg hNpos.le _) (Real.rpow_nonneg hNpos.le _) hνN hgs
      hρ₀b hSEle hlamk hNrel hKc hC1 hC2 hC0
  refine le_trans (le_of_eq ?_) harith
  rw [ha1, ha2]

end Layer
end BoussinesqBlowup
