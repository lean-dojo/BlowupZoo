/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Original.Basic
import BoussinesqBlowup.Original.Layer.Strain
import BoussinesqBlowup.Original.Layer.TimeRates.Core.Propagator

public import BoussinesqBlowup.Original.Layer.TimeRates.Shear.NodeShear.CrossTerm

/-!
# Time rows of the node part of the shear

Bounds the time derivatives of the node part of the shear decomposition at the site
(`shearDecomp_node_rows`). Column by column, the node part of the shear of a piece packet is a
rotation of a combination of amplitude jets (`shearDecomp_node_rows_aux_entry`), whose node rows
come from those of the amplitude jets of the packet (`shearDecomp_node_rows_aux_AK`). The time rows
of the wave vector shear and the sharp cross term are in
`BoussinesqBlowup.Layer.TimeRates.Shear.NodeShear.CrossTerm`.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff ENNReal NNReal
namespace BoussinesqBlowup
namespace Layer

open PDE

/-- The facts about the phase and the pieces used by the node rows. Above a threshold, at each time
of the stage the phase vanishes at the origin, its gradient there is `ξ_N` (so `N ∇X(0) = ξ`), it is
smooth with `PhaseHyp`, `N ≥ 1`, and the vorticity coefficients of every piece `n ≥ 1` are smooth
and supported in the ball of radius `γ* ℓ`. -/
private theorem shearDecomp_node_rows_aux_xi (Pr : Profiles) (β Cg : ℝ) :
    ∃ Nthr : ℝ, ∀ (p : LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : Background} (R : RecipeKin κ p.M B) (K' : S4Const) (Nprev : ℝ),
      GaugeHyp κ p B K' Nprev Cg → S4Hyp R p K' →
      ∀ s ∈ Icc B.tIn B.τ,
        R.X s 0 = 0 ∧ gradV (R.X s) 0 = R.xiN s ∧ p.N • gradV (R.X s) 0 = R.xi p.N s ∧
        ContDiff ℝ ∞ (R.X s) ∧
        PhaseHyp (R.X s) p.M p.gammaStar K'.CX (p.gammaStar * p.ell) ∧ 1 ≤ p.N ∧
        ∀ n, 1 ≤ n → ∀ (l : ℕ) (q : Fin 2),
          ContDiff ℝ ∞ ((piece Pr p R Nprev n).om.g l q s) ∧
          tsupport ((piece Pr p R Nprev n).om.g l q s) ⊆
            Metric.ball (0 : R2) (p.gammaStar * p.ell) := by
  obtain ⟨Nph, hphase⟩ := phaseHyp_of_gaugeHyp β Cg
  obtain ⟨N0, h0⟩ := piece_smooth Pr β Cg
  refine ⟨max Nph N0, fun p hpβ hpN κ B R K' Nprev hG hH s hs ↦ ?_⟩
  obtain ⟨hNph, hN0⟩ := max_le_iff.1 hpN
  have hN1 : 1 ≤ p.N := (Real.one_lt_exp_iff.2 one_pos).le.trans hG.N_ge
  have hodd : ∀ x, R.X s (-x) = -R.X s x := (hH.phaseHX s hs).odd
  have hX0 : R.X s 0 = 0 := by have h := hodd 0; rw [neg_zero] at h; linarith
  have hpdX0 : ∀ i : Fin 2, pd i (R.X s) 0 = R.xiN s i := by
    intro i
    have h := fderiv_poly_eval_zero_e (R.Xt s)
    fin_cases i
    · exact h.1
    · exact h.2
  have hgradV : gradV (R.X s) 0 = R.xiN s := by
    rw [eq_smul_e_add_smul_e (R.xiN s)]; unfold gradV; rw [hpdX0 0, hpdX0 1]
  obtain ⟨hsp, hball⟩ := layer_tsupport_subset_seedSupp Pr p R K' Nprev hH s hs
  refine ⟨hX0, hgradV, by rw [hgradV]; rfl, uLayer_decay_X_aux R s,
      hphase p hpβ hNph R K' Nprev hG hH s hs, hN1,
    fun n hn l q ↦ ⟨(h0 p hpβ hN0 R K' Nprev hG hH n hn s hs l q).2.1.1,
      ((hsp n hn l q).2.1).trans hball⟩⟩

/-- `shearDecomp_node_entries` for the vorticity packets of the pieces of a layer, with
`η = l ξ`. -/
private theorem shearDecomp_node_rows_aux_entries (Pr : Profiles) (β Cg : ℝ) (K : ℕ) :
    ∃ Nthr : ℝ, ∀ (p : LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : Background} (R : RecipeKin κ p.M B) (K' : S4Const) (Nprev : ℝ),
      GaugeHyp κ p B K' Nprev Cg → S4Hyp R p K' →
      ∀ s ∈ Icc B.tIn B.τ, ∀ n, 1 ≤ n → ∀ (l : ℕ), 1 ≤ l → ∀ (q b : Fin 2),
        fderiv ℝ (uK p.N (phiL l (R.X s)) (Analysis.slotPhase q)
          ((piece Pr p R Nprev n).om.g l q s) K)
          0 (e b) -
            (((piece Pr p R Nprev n).om.g l q s 0 * Real.cos (Analysis.slotPhase q)) •
              shearCLM (R.xi p.N s)) (e b) =
          perp (∑ a : Fin 2, (Complex.exp (Complex.I * Analysis.slotPhase q) *
            (pdC a (pdC b (parAK p.N (phiL l (R.X s)) ((piece Pr p R Nprev n).om.g l q s) K)) 0 +
              Complex.I *
                (pdC a (parAK p.N (phiL l (R.X s)) ((piece Pr p R Nprev n).om.g l q s) K) 0 *
                  ((((l : ℕ) : ℝ) • R.xi p.N s) b : ℝ) +
                (((((l : ℕ) : ℝ) • R.xi p.N s) a : ℝ) *
                  pdC b (parAK p.N (phiL l (R.X s)) ((piece Pr p R Nprev n).om.g l q s) K) 0)) -
              (parAK p.N (phiL l (R.X s)) ((piece Pr p R Nprev n).om.g l q s) K 0 -
                  parA p.N (phiL l (R.X s)) ((piece Pr p R Nprev n).om.g l q s) 0 0) *
                ((((l : ℕ) : ℝ) • R.xi p.N s) a : ℝ) *
                  ((((l : ℕ) : ℝ) • R.xi p.N s) b : ℝ))).re • e a) := by
  obtain ⟨Nthr, hxi⟩ := shearDecomp_node_rows_aux_xi Pr β Cg
  refine ⟨Nthr, fun p hpβ hpN κ B R K' Nprev hG hH s hs n hn l hl q b ↦ ?_⟩
  obtain ⟨_, -, hNxi, -, hph, hN1, henv⟩ := hxi p hpβ hpN R K' Nprev hG hH s hs
  obtain ⟨hg, hgs⟩ := henv n hn l q
  rw [← hNxi]
  exact shearDecomp_node_entries (R.X s) p.M p.gammaStar K'.CX (p.gammaStar * p.ell)
      hph p.N hN1 l hl
    (Analysis.slotPhase q) _ hg hgs K b

/-- The real part of `e^(iϑ) (A + i (B η_b + η_a C) - D η_a η_b)` written as
`cos ϑ (...) - sin ϑ (...)` with the real and imaginary parts of `A`, `B`, `C`, `D`. -/
private theorem shearDecomp_node_rows_aux_re (ϑ : ℝ) (A B C D : ℂ) (ηa ηb : ℝ) :
    (Complex.exp (Complex.I * ϑ) * (A + Complex.I * (B * (ηb : ℂ) + (ηa : ℂ) * C) -
      D * (ηa : ℂ) * (ηb : ℂ))).re =
      Real.cos ϑ * (A.re - ηb * B.im - ηa * C.im - ηa * ηb * D.re) -
        Real.sin ϑ * (A.im + ηb * B.re + ηa * C.re - ηa * ηb * D.im) := by
  have hre : (Complex.exp (Complex.I * ϑ)).re = Real.cos ϑ := by
    rw [Complex.exp_re]; simp
  have him : (Complex.exp (Complex.I * ϑ)).im = Real.sin ϑ := by
    rw [Complex.exp_im]; simp
  simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.sub_re,
      Complex.sub_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, hre, him]
  ring

/-- A finite sum of smooth curves in a normed space is smooth on `[a, b]`, and its derivatives there
are the sums of their derivatives. -/
theorem shearDecomp_node_rows_aux_sum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : ℝ} (hab : a < b)
    {ι : Type*} (s : Finset ι) (f : ι → ℝ → E)
    (hf : ∀ k ∈ s, ContDiffOn ℝ ∞ (f k) (Icc a b)) (n : ℕ)
    (t : ℝ) (ht : t ∈ Icc a b) :
    ContDiffOn ℝ ∞ (fun x ↦ ∑ k ∈ s, f k x) (Icc a b) ∧
    iteratedDerivWithin n (fun x ↦ ∑ k ∈ s, f k x) (Icc a b) t = ∑ k ∈ s,
      iteratedDerivWithin n (f k) (Icc a b) t := by
  classical
  have hU : UniqueDiffOn ℝ (Icc a b) := uniqueDiffOn_Icc hab
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨by simpa using contDiffOn_const, ?_⟩
    simp only [Finset.sum_empty]
    rw [iteratedDerivWithin_const]; split_ifs <;> rfl
  | insert k s hk ih =>
    have hfk : ContDiffOn ℝ ∞ (f k) (Icc a b) := hf k (Finset.mem_insert_self _ _)
    obtain ⟨hsm, heq⟩ := ih (fun k' hk' ↦ hf k' (Finset.mem_insert_of_mem hk'))
    refine ⟨?_, ?_⟩
    · simpa [Finset.sum_insert hk] using hfk.add hsm
    · simp only [Finset.sum_insert hk]
      rw [← heq]
      have h1 : ContDiffWithinAt ℝ (n : ℕ) (f k) (Icc a b) t :=
        (hfk t ht).of_le (by exact_mod_cast le_top)
      have h2 : ContDiffWithinAt ℝ (n : ℕ) (fun x ↦ ∑ k ∈ s, f k x) (Icc a b) t :=
        (hsm t ht).of_le (by exact_mod_cast le_top)
      exact iteratedDerivWithin_fun_add ht hU h1 h2

/-- A curve `c(x) V` with a smooth scalar `c` and a fixed vector `V` is smooth, and its derivatives
are the derivatives of `c` times `V`. -/
theorem shearDecomp_node_rows_aux_smul_const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : ℝ} (hab : a < b)
    (c : ℝ → ℝ) (hc : ContDiffOn ℝ ∞ c (Icc a b)) (V : E) (n : ℕ) (t : ℝ) (ht : t ∈ Icc a b) :
    ContDiffOn ℝ ∞ (fun x ↦ c x • V) (Icc a b) ∧
    iteratedDerivWithin n (fun x ↦ c x • V) (Icc a b) t =
      (iteratedDerivWithin n c (Icc a b) t) • V := by
  have hU : UniqueDiffOn ℝ (Icc a b) := uniqueDiffOn_Icc hab
  refine ⟨hc.smul contDiffOn_const, ?_⟩
  have hcn : ContDiffWithinAt ℝ (n : ℕ) c (Icc a b) t := (hc t ht).of_le (by exact_mod_cast le_top)
  have h := ContinuousLinearMap.iteratedFDerivWithin_comp_left
      ((ContinuousLinearMap.id ℝ ℝ).smulRight V) hcn hU ht le_rfl
  rw [iteratedDerivWithin_eq_iteratedFDerivWithin, iteratedDerivWithin_eq_iteratedFDerivWithin]
  have hfun : (fun x ↦ c x • V) = ((ContinuousLinearMap.id ℝ ℝ).smulRight V) ∘ c := by rfl
  rw [hfun, h]
  simp

/-- The elementary map `v ↦ ⟨e_b', v⟩ (e_a')^⊥` has norm at most one and sends `e_b''` to `(e_a')^⊥`
if `b'' = b'` and to zero otherwise. -/
private theorem shearDecomp_node_rows_aux_elem (a' b' : Fin 2) :
    ‖(ContinuousLinearMap.smulRight (innerSL ℝ (e b')) (perp (e a')) : R2 →L[ℝ] R2)‖ ≤ 1 ∧
    ∀ b'' : Fin 2, (ContinuousLinearMap.smulRight (innerSL ℝ (e b')) (perp (e a')) : R2 →L[ℝ] R2)
      (e b'') =
      (if b'' = b' then (1 : ℝ) else 0) • perp (e a') := by
  have hin : ∀ (i : Fin 2) (v : R2), inner ℝ (e i) v = v i := by
    intro i v; simp [e, EuclideanSpace.inner_single_left]
  refine ⟨ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun v ↦ ?_), fun b'' ↦ ?_⟩
  · rw [ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, hin, norm_smul,
        Tower.frame2D_facts_aux_norm_perp,
      one_mul]
    have h1 : ‖(e a' : R2)‖ = 1 := by simp [e]
    rw [h1, mul_one, Real.norm_eq_abs]
    have hs : v b' ^ 2 ≤ ∑ i : Fin 2, v i ^ 2 :=
      Finset.single_le_sum (f := fun i : Fin 2 ↦ v i ^ 2) (fun i _ ↦ sq_nonneg _)
        (Finset.mem_univ b')
    have h2 : ‖v‖ ^ 2 = ∑ i : Fin 2, v i ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]
    rw [← h2, ← sq_abs] at hs
    exact (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).1 hs
  · rw [ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, hin]
    simp [e, eq_comm]

/-- A linear map of the plane whose columns are `F e_b' = (∑_a' H a' b' e_a')^⊥` is the combination
`∑ H a' b'` of the elementary maps `v ↦ ⟨e_b', v⟩ (e_a')^⊥`. -/
private theorem shearDecomp_node_rows_aux_cols (F : R2 →L[ℝ] R2) (H : Fin 2 → Fin 2 → ℝ)
    (hF : ∀ b' : Fin 2, F (e b') = perp (∑ a' : Fin 2, H a' b' • e a')) :
    F = ∑ a' : Fin 2, ∑ b' : Fin 2,
      H a' b' • (ContinuousLinearMap.smulRight (innerSL ℝ (e b')) (perp (e a')) : R2 →L[ℝ] R2) := by
  have hperp_lin : ∀ (u v : R2) (c d : ℝ), perp (c • u + d • v) = c • perp u + d • perp v := by
    intro u v c d; ext i; fin_cases i <;> simp [perp, e]; ring
  apply ContinuousLinearMap.ext
  intro v
  rw [eq_smul_e_add_smul_e v, map_add, map_smul, map_smul, hF 0, hF 1]
  simp only [Fin.sum_univ_two, add_apply, smul_apply, map_add, map_smul,
    (shearDecomp_node_rows_aux_elem _ _).2, hperp_lin]
  simp only [Fin.isValue, ↓reduceIte, one_smul, zero_smul, smul_zero, add_zero, zero_add,
      Fin.zero_eq_one_iff, OfNat.ofNat_ne_one, one_ne_zero]

/-- Time rows of a family of linear maps from its entries. If the columns of `F s` are
`(∑_a' H a' b' s e_a')^⊥` with smooth entries whose `j`-th time derivatives are at most `M j t`,
then `F` is smooth on `[a, b]` and `‖∂ₜ^j F‖ ≤ 4 M j t`. -/
theorem shearDecomp_node_rows_aux_clm {a b : ℝ} (hab : a < b) (F : ℝ → (R2 →L[ℝ] R2))
    (H : Fin 2 → Fin 2 → ℝ → ℝ)
    (hF : ∀ s ∈ Icc a b, ∀ b' : Fin 2, F s (e b') = perp (∑ a' : Fin 2, H a' b' s • e a'))
    (hH : ∀ a' b', ContDiffOn ℝ ∞ (H a' b') (Icc a b)) (jm : ℕ) (M : ℕ → ℝ → ℝ)
    (hM : ∀ a' b', ∀ j ≤ jm, ∀ t ∈ Icc a b, |iteratedDerivWithin j (H a' b') (Icc a b) t| ≤ M j t) :
    ContDiffOn ℝ ∞ F (Icc a b) ∧ ∀ j ≤ jm, ∀ t ∈ Icc a b, ‖iteratedDerivWithin j F (Icc a b) t‖ ≤
      4 * M j t := by
  have hFeq : EqOn F (fun s ↦ ∑ a' : Fin 2, ∑ b' : Fin 2,
      H a' b' s • (ContinuousLinearMap.smulRight (innerSL ℝ (e b')) (perp (e a')) : R2 →L[ℝ] R2))
        (Icc a b) :=
    fun s hs ↦ shearDecomp_node_rows_aux_cols (F s) (fun a' b' ↦ H a' b' s) (hF s hs)
  have hterm : ∀ a' b', ContDiffOn ℝ ∞ (fun s ↦ H a' b' s •
      (ContinuousLinearMap.smulRight (innerSL ℝ (e b')) (perp (e a')) : R2 →L[ℝ] R2)) (Icc a b) :=
    fun a' b' ↦ (hH a' b').smul contDiffOn_const
  have hinner : ∀ a', ContDiffOn ℝ ∞ (fun s ↦ ∑ b' : Fin 2, H a' b' s •
      (ContinuousLinearMap.smulRight (innerSL ℝ (e b')) (perp (e a')) : R2 →L[ℝ] R2)) (Icc a b) :=
    fun a' ↦
      (shearDecomp_node_rows_aux_sum hab Finset.univ _ (fun b' _ ↦ hterm a' b') 0 a
        (left_mem_Icc.2 hab.le)).1
  have hsm : ContDiffOn ℝ ∞ (fun s ↦ ∑ a' : Fin 2, ∑ b' : Fin 2,
      H a' b' s • (ContinuousLinearMap.smulRight (innerSL ℝ (e b')) (perp (e a')) : R2 →L[ℝ] R2))
        (Icc a b) :=
    (shearDecomp_node_rows_aux_sum hab Finset.univ _ (fun a' _ ↦ hinner a') 0 a
      (left_mem_Icc.2 hab.le)).1
  refine ⟨hsm.congr hFeq, fun j hj t ht ↦ ?_⟩
  rw [iteratedDerivWithin_congr hFeq ht,
      (shearDecomp_node_rows_aux_sum hab Finset.univ _ (fun a' _ ↦ hinner a') j t ht).2]
  have hin2 : ∀ a', iteratedDerivWithin j (fun s ↦ ∑ b' : Fin 2, H a' b' s •
      (ContinuousLinearMap.smulRight (innerSL ℝ (e b')) (perp (e a')) : R2 →L[ℝ] R2)) (Icc a b) t =
      ∑ b' : Fin 2, iteratedDerivWithin j (H a' b') (Icc a b) t •
        (ContinuousLinearMap.smulRight (innerSL ℝ (e b')) (perp (e a')) : R2 →L[ℝ] R2) := by
    intro a'
    rw [(shearDecomp_node_rows_aux_sum hab Finset.univ _ (fun b' _ ↦ hterm a' b') j t ht).2]
    exact Finset.sum_congr rfl (fun b' _ ↦
        (shearDecomp_node_rows_aux_smul_const hab _ (hH a' b') _ j t ht).2)
  simp only [hin2]
  calc ‖∑ a' : Fin 2, ∑ b' : Fin 2, iteratedDerivWithin j (H a' b') (Icc a b) t •
        (ContinuousLinearMap.smulRight (innerSL ℝ (e b')) (perp (e a')) : R2 →L[ℝ] R2)‖
      ≤ ∑ a' : Fin 2, ∑ b' : Fin 2, ‖iteratedDerivWithin j (H a' b') (Icc a b) t •
        (ContinuousLinearMap.smulRight (innerSL ℝ (e b')) (perp (e a')) : R2 →L[ℝ] R2)‖ :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun a' _ ↦ norm_sum_le _ _)
    _ ≤ ∑ _ : Fin 2, ∑ _ : Fin 2, M j t := by
        refine Finset.sum_le_sum fun a' _ ↦ Finset.sum_le_sum fun b' _ ↦ ?_
        rw [norm_smul, Real.norm_eq_abs]
        exact (mul_le_mul (hM a' b' j hj t ht) (shearDecomp_node_rows_aux_elem a' b').1
            (norm_nonneg _)
          ((abs_nonneg _).trans (hM a' b' j hj t ht))).trans (by rw [mul_one])
    _ = 4 * M j t := by simp; ring

/-- The real form of `shearDecomp_node_rows_aux_entries`: column `b` of the node part of the shear
of a piece packet is the rotation of `∑_a` of `cos ϑ` times a combination of the real parts minus
`sin ϑ` times the same combination of the imaginary parts of `∂_a ∂_b A_K(0)`, `∂_a A_K(0)`,
`∂_b A_K(0)` and `(A_K - a₀)(0)`, weighted by `η = l ξ`. -/
private theorem shearDecomp_node_rows_aux_entry (Pr : Profiles) (β Cg : ℝ) (K : ℕ) :
    ∃ Nthr : ℝ, ∀ (p : LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : Background} (R : RecipeKin κ p.M B) (K' : S4Const) (Nprev : ℝ),
      GaugeHyp κ p B K' Nprev Cg → S4Hyp R p K' →
      ∀ s ∈ Icc B.tIn B.τ, ∀ n, 1 ≤ n → ∀ (l : ℕ), 1 ≤ l → ∀ (q b : Fin 2),
        (fderiv ℝ (uK p.N (phiL l (R.X s)) (Analysis.slotPhase q)
          ((piece Pr p R Nprev n).om.g l q s) K) 0 -
            ((piece Pr p R Nprev n).om.g l q s 0 * Real.cos (Analysis.slotPhase q)) •
              shearCLM (R.xi p.N s)) (e b) =
          perp (∑ a : Fin 2,
            (Real.cos (Analysis.slotPhase q) *
                ((pdC a
                  (pdC b (parAK p.N (phiL l (R.X s)) ((piece Pr p R Nprev n).om.g l q s) K)) 0).re -
                  ((((l : ℕ) : ℝ) • R.xi p.N s) b) *
                    (pdC a (parAK p.N (phiL l (R.X s))
                      ((piece Pr p R Nprev n).om.g l q s) K) 0).im -
                  ((((l : ℕ) : ℝ) • R.xi p.N s) a) *
                    (pdC b (parAK p.N (phiL l (R.X s))
                      ((piece Pr p R Nprev n).om.g l q s) K) 0).im -
                  ((((l : ℕ) : ℝ) • R.xi p.N s) a) * ((((l : ℕ) : ℝ) • R.xi p.N s) b) *
                    (parAK p.N (phiL l (R.X s)) ((piece Pr p R Nprev n).om.g l q s) K 0 -
                      parA p.N (phiL l (R.X s)) ((piece Pr p R Nprev n).om.g l q s) 0 0).re) -
              Real.sin (Analysis.slotPhase q) *
                ((pdC a
                  (pdC b (parAK p.N (phiL l (R.X s)) ((piece Pr p R Nprev n).om.g l q s) K)) 0).im +
                  ((((l : ℕ) : ℝ) • R.xi p.N s) b) *
                    (pdC a (parAK p.N (phiL l (R.X s))
                      ((piece Pr p R Nprev n).om.g l q s) K) 0).re +
                  ((((l : ℕ) : ℝ) • R.xi p.N s) a) *
                    (pdC b (parAK p.N (phiL l (R.X s))
                      ((piece Pr p R Nprev n).om.g l q s) K) 0).re -
                  ((((l : ℕ) : ℝ) • R.xi p.N s) a) * ((((l : ℕ) : ℝ) • R.xi p.N s) b) *
                    (parAK p.N (phiL l (R.X s)) ((piece Pr p R Nprev n).om.g l q s) K 0 -
                      parA p.N (phiL l (R.X s)) ((piece Pr p R Nprev n).om.g l q s) 0
                        0).im)) • e a) := by
  obtain ⟨Nthr, hent⟩ := shearDecomp_node_rows_aux_entries Pr β Cg K
  refine ⟨Nthr, fun p hpβ hpN κ B R K' Nprev hG hH s hs n hn l hl q b ↦ ?_⟩
  rw [sub_apply, hent p hpβ hpN R K' Nprev hG hH s hs n hn l hl q b]
  congr 1
  refine Finset.sum_congr rfl (fun a _ ↦ ?_)
  rw [shearDecomp_node_rows_aux_re]

/-- A function of time with time rows `P t rowG c j R ^ j` has node rows `P t 1 ^ m rowG c j R ^ j`
as a field constant in space. -/
theorem shearDecomp_node_rows_aux_tfam {a b : ℝ} {f : ℝ → ℝ} (hf : ContDiffOn ℝ ∞ f (Icc a b))
    {jm : ℕ} {P : ℝ → ℝ}
    {c R : ℝ} (hP : ∀ t, 0 ≤ P t) (hc : 0 ≤ c) (hR : 0 ≤ R)
    (hrow : ∀ j ≤ jm, ∀ t ∈ Icc a b, |iteratedDerivWithin j f (Icc a b) t| ≤
      P t * (rowG c j * R ^ j)) :
    NodeTimeRows (Icc a b) (fun t _ ↦ f t) jm 0 (fun j m t ↦
      P t * (1 : ℝ) ^ m * (rowG c j * R ^ j)) := by
  refine xiShear_timeRows_aux_time hf (fun j hj t ht ↦ ?_) (fun j m t ↦ ?_) 0
  · rw [one_pow, mul_one]; exact hrow j hj t ht
  · have : 0 ≤ rowG c j := by unfold rowG; positivity
    have := hP t
    positivity

/-- Node rows pass to jets at the origin: if `g` has node rows `P Λ ^ m rowG c j R ^ j`, then for
`|w| ≤ mt` the function of time `∂_w g(t)(0)` has node rows `P Λ ^ |w| rowG c j R ^ j`. -/
theorem shearDecomp_node_rows_aux_jet {a b : ℝ} (hab : a < b) {g : ℝ → R2 → ℝ} {jm mt : ℕ}
    {P : ℝ → ℝ} {c Λ R : ℝ}
    (hP : ∀ t, 0 ≤ P t) (hc : 0 ≤ c) (hΛ : 0 ≤ Λ) (hR : 0 ≤ R)
    (hg : NodeTimeRows (Icc a b) g jm mt (fun j m t ↦ P t * Λ ^ m * (rowG c j * R ^ j)))
    (w : List (Fin 2)) (hw : w.length ≤ mt) :
    NodeTimeRows (Icc a b) (fun t _ ↦ iteratedPartialDeriv w (g t) 0) jm 0
      (fun j m t ↦ (P t * Λ ^ w.length) * (1 : ℝ) ^ m * (rowG c j * R ^ j)) := by
  refine shearDecomp_node_rows_aux_tfam (nodeRows_smooth hab hg w) (fun t ↦ by
    have := hP t; positivity) hc hR ?_
  intro j hj t ht
  have h := hg.2 w hw j hj t ht
  calc |iteratedDerivWithin j (fun s ↦ iteratedPartialDeriv w (g s) 0) (Icc a b) t| ≤
        P t * Λ ^ w.length * (rowG c j * R ^ j) := h
    _ = _ := by ring

/-- Node rows pass to a family that agrees with the given one at every time of `J`. -/
theorem shearDecomp_node_rows_aux_congr {a b : ℝ} {f g : ℝ → R2 → ℝ} {jm mt : ℕ} {A : ℕ → ℕ → ℝ → ℝ}
    (hf : NodeTimeRows (Icc a b) f jm mt A) (hfg : ∀ t ∈ Icc a b, ∀ x, f t x = g t x) :
    NodeTimeRows (Icc a b) g jm mt A := by
  obtain ⟨⟨ρ, hρ, hj⟩, hrows⟩ := hf
  refine ⟨⟨ρ, hρ, hj.congr fun z hz ↦ (hfg z.1 hz.1 z.2).symm⟩, fun w hw j' hj' t ht ↦ ?_⟩
  have hfun : ∀ s ∈ Icc a b, iteratedPartialDeriv w (g s) 0 = iteratedPartialDeriv w (f s) 0 := by
    intro s hs
    have : g s = f s := funext fun x ↦ (hfg s hs x).symm
    rw [this]
  rw [iteratedDerivWithin_congr (f := fun s ↦ iteratedPartialDeriv w (g s) 0) hfun ht]
  exact hrows w hw j' hj' t ht

/-- The phase `l X` of harmonic `l` has partial derivatives `l ∂_d X` and squared gradient
`l² |∇X|²`. -/
theorem shearDecomp_node_rows_aux_phiL (l : ℕ) (X : R2 → ℝ) (hX : ContDiff ℝ ∞ X)
    (d : Fin 2) (x : R2) :
    pd d (phiL l X) x = (l : ℝ) * pd d X x ∧ gradSq (phiL l X) x = (l : ℝ) ^ 2 * gradSq X x := by
  have hpd : ∀ d' : Fin 2, pd d' (phiL l X) x = (l : ℝ) * pd d' X x := by
    intro d'
    unfold pd phiL
    rw [fderiv_const_mul ((hX.differentiable (by simp)) x)]
    rfl
  refine ⟨hpd d, ?_⟩
  unfold gradSq
  rw [hpd 0, hpd 1]; ring

/-- Node rows of the form `af t Λ₁ ^ m rowG c₁ j R₁ ^ j` give node rows with every larger `af'`,
`Λ`, `c` and `R`, for `2 ≤ c₁ ≤ c`. -/
theorem shearDecomp_node_rows_aux_regrade {a b : ℝ} {c₁ c : ℝ} (hc₁ : 2 ≤ c₁) (hc : c₁ ≤ c)
    {f : ℝ → R2 → ℝ} {jm mt : ℕ}
    {af af' : ℝ → ℝ} (haf : ∀ t, 0 ≤ af t) (haf' : ∀ t ∈ Icc a b, af t ≤ af' t) {Λ₁ Λ R₁ R : ℝ}
    (hΛ1 : 0 ≤ Λ₁) (hΛ1' : Λ₁ ≤ Λ)
    (hR1 : 0 ≤ R₁) (hR1' : R₁ ≤ R)
    (hf : NodeTimeRows (Icc a b) f jm mt (fun j m t ↦ af t * Λ₁ ^ m * (rowG c₁ j * R₁ ^ j))) :
    NodeTimeRows (Icc a b) f jm mt (fun j m t ↦ af' t * Λ ^ m * (rowG c j * R ^ j)) := by
  have h1 := nodeRows_shp_regrade hc₁ haf haf' hΛ1 hΛ1' hR1 hR1' hf
  refine nodeRows_mono h1 le_rfl le_rfl fun j _ m _ t ht ↦ ?_
  have hrow := timeRows_solOp_aux_rowG_mono (by linarith : (1 : ℝ) ≤ c₁) hc j
  have h0 : 0 ≤ af' t * Λ ^ m :=
    mul_nonneg ((haf t).trans (haf' t ht)) (pow_nonneg (hΛ1.trans hΛ1') m)
  have hR0 : 0 ≤ R ^ j := pow_nonneg (hR1.trans hR1') j
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hrow hR0) h0

/-- The node rows of the amplitude jets of one piece packet. Above a threshold, after the ramp and
with time rows `bbar L ^ a` of the amplitude generator, for piece `n`, harmonic `l ≥ 1` and slot `q`
there are sizes `G`, `Rr ≤ 36 c ^ 13 (L + bbar σ)`, `S`, `S'` and `E ≥ 1` such that `N l ≤ 2E`,
`|η_a| ≤ E`, `G` is polylogarithmic times `N ^ (2β)`, and `S` is at most
`(K + 1) (1 + 60 c ^ 12 G² / E) ^ K` times the amplitude size
`3 c ^ 6 ν l c (log N) ^ c envScale n t / E²`, with an extra factor `60 c ^ 12 G² / E` for `S'`.

With these sizes, the components of `η = l ξ` have node rows `E rowG c j Rr ^ j`, the jets of order
`|w| ≤ 2` at the origin of the real and imaginary parts of `parAK` have node rows
`S G ^ |w| rowG c j Rr ^ j`, and the real and imaginary parts of `(parAK - parA 0)(0)` have node
rows `S' rowG c j Rr ^ j`. -/
private theorem shearDecomp_node_rows_aux_AK (Pr : Profiles) (β Cg : ℝ) (K : ℕ) :
    ∃ c : ℝ, 2 ≤ c ∧ ∃ Nthr : ℝ, ∀ (p : LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : Background} (R : RecipeKin κ p.M B) (K' : S4Const) (Nprev : ℝ),
      GaugeHyp κ p B K' Nprev Cg → S4Hyp R p K' → AmpBound p R →
      ∀ (i : ℕ) (L : ℝ), BgTimeData κ p B K' i L →
      ∀ (t₁ bbar : ℝ), B.tIn + Nprev⁻¹ ≤ t₁ → t₁ < B.τ →
      (∀ a ≤ i, ∀ s ∈ Icc t₁ B.τ,
        ‖iteratedDerivWithin a (fun s ↦ ampGen (aCoef B R.Xt s) (bCoef R.Xt s)) (Icc t₁ B.τ) s‖ ≤
          bbar * L ^ a) →
      2 * K + 2 ≤ 2 * p.M + 3 →
      ∀ (n : ℕ), 1 ≤ n → n ≤ p.M → ∀ (l : ℕ), 1 ≤ l → ∀ (q : Fin 2),
        ∃ (G Rr : ℝ) (S S' E : ℝ → ℝ), 1 ≤ G ∧ 0 ≤ Rr ∧ Rr ≤ 36 * c ^ 13 * (L + bbar * B.sigma κ) ∧
          (∀ t, 0 ≤ S t) ∧ (∀ t, 0 ≤ S' t) ∧ (∀ t, 0 ≤ E t) ∧ (∀ t ∈ Icc t₁ B.τ, 1 ≤ E t) ∧
          (∀ t ∈ Icc t₁ B.τ, ContDiffOn ℝ ∞
            (parAK p.N (phiL l (R.X t)) ((piece Pr p R Nprev n).om.g l q t) K)
            (Metric.ball 0 (2 * (p.gammaStar * p.ell)))) ∧
          G ≤ 2 * 4 ^ K * (432 * c ^ 19 * 4 ^ (2 * K + 3) * Real.log p.N ^ c *
            p.gauge Cg ^ 3 * lamPow p 1) ∧
          (∀ t ∈ Icc t₁ B.τ, p.N * l ≤ 2 * E t) ∧
          (∀ t ∈ Icc t₁ B.τ, ∀ a : Fin 2, |((l : ℝ) • R.xi p.N t) a| ≤ E t) ∧
          (∀ t ∈ Icc t₁ B.τ, S t ≤ ((K : ℝ) + 1) * (1 + 60 * c ^ 12 * (G ^ 2 / E t)) ^ K *
            (3 * c ^ 6 * (|B.nu κ p.N * l| *
              (c * Real.log p.N ^ c * envScale p R n t)) / E t ^ 2)) ∧
          (∀ t ∈ Icc t₁ B.τ, S' t ≤ ((K : ℝ) + 1) * (1 + 60 * c ^ 12 * (G ^ 2 / E t)) ^ K *
            (60 * c ^ 12 * (G ^ 2 / E t)) *
            (3 * c ^ 6 * (|B.nu κ p.N * l| *
              (c * Real.log p.N ^ c * envScale p R n t)) / E t ^ 2)) ∧
          (∀ a : Fin 2, NodeTimeRows (Icc t₁ B.τ) (fun t _ ↦ ((l : ℝ) • R.xi p.N t) a) (i + 1) 0
            (fun j m t ↦ E t * (1 : ℝ) ^ m * (rowG c j * Rr ^ j))) ∧
          (∀ w : List (Fin 2), w.length ≤ 2 →
            NodeTimeRows (Icc t₁ B.τ) (fun t _ ↦ iteratedPartialDeriv w
              (fun x ↦ (parAK p.N (phiL l (R.X t)) ((piece Pr p R Nprev n).om.g l q t) K x).re) 0)
                (i + 1) 0
              (fun j m t ↦ (S t * G ^ w.length) * (1 : ℝ) ^ m * (rowG c j * Rr ^ j)) ∧
            NodeTimeRows (Icc t₁ B.τ) (fun t _ ↦ iteratedPartialDeriv w
              (fun x ↦ (parAK p.N (phiL l (R.X t)) ((piece Pr p R Nprev n).om.g l q t) K x).im) 0)
                (i + 1) 0
              (fun j m t ↦ (S t * G ^ w.length) * (1 : ℝ) ^ m * (rowG c j * Rr ^ j))) ∧
          NodeTimeRows (Icc t₁ B.τ) (fun t _ ↦
              (parAK p.N (phiL l (R.X t)) ((piece Pr p R Nprev n).om.g l q t) K 0 -
                parA p.N (phiL l (R.X t)) ((piece Pr p R Nprev n).om.g l q t) 0 0).re) (i + 1) 0
            (fun j m t ↦ S' t * (1 : ℝ) ^ m * (rowG c j * Rr ^ j)) ∧
          NodeTimeRows (Icc t₁ B.τ) (fun t _ ↦
              (parAK p.N (phiL l (R.X t)) ((piece Pr p R Nprev n).om.g l q t) K 0 -
                parA p.N (phiL l (R.X t)) ((piece Pr p R Nprev n).om.g l q t) 0 0).im) (i + 1) 0
            (fun j m t ↦ S' t * (1 : ℝ) ^ m * (rowG c j * Rr ^ j)) := by
  obtain ⟨c₁, hc₁, N₁, -, h₁⟩ := nodeRows_piece Pr β Cg
  obtain ⟨c₂, hc₂, N₂, h₂⟩ := nodeRows_dX_recipe_split Pr β Cg
  obtain ⟨c₃, hc₃, N₃, h₃⟩ := nodeRows_gradSqInv_recipe_split Pr β Cg
  obtain ⟨N₄, h₄⟩ := shearDecomp_node_rows_aux_xi Pr β Cg
  refine ⟨max c₁ (max c₂ c₃), le_max_of_le_left hc₁, max (max N₁ N₂) (max N₃ N₄), ?_⟩
  intro p hβ hN κ B R K' Nprev hG hS hA i L hbg t₁ bbar ht₁ ht₁τ hamp hK n hn hnM l hl q
  set c : ℝ := max c₁ (max c₂ c₃)
  have hc1c : c₁ ≤ c := le_max_left _ _
  have hc2c : c₂ ≤ c := (le_max_left _ _).trans (le_max_right _ _)
  have hc3c : c₃ ≤ c := (le_max_right _ _).trans (le_max_right _ _)
  have hc2 : 2 ≤ c := hc₁.trans hc1c
  have hN1 : N₁ ≤ p.N := le_trans (by simp only [le_max_iff, le_refl, true_or]) hN
  have hN2 : N₂ ≤ p.N := le_trans (by simp only [le_max_iff, le_refl, true_or, or_true]) hN
  have hN3 : N₃ ≤ p.N := le_trans (by simp only [le_max_iff, le_refl, true_or, or_true]) hN
  have hN4 : N₄ ≤ p.N := le_trans (by simp only [le_max_iff, le_refl, or_true]) hN
  obtain ⟨hNpos, hlog, hgpos, hg1⟩ := gauge_basic_bounds p hG
  have hab : t₁ < B.τ := ht₁τ
  have hNp1 : 1 ≤ Nprev := hG.Nprev.1
  have htIn : B.tIn ≤ t₁ := le_trans (le_add_of_nonneg_right (inv_nonneg.2 (by linarith))) ht₁
  have hJsub : Icc t₁ B.τ ⊆ Icc B.tIn B.τ := Icc_subset_Icc htIn le_rfl
  set MX : ℝ := p.gauge Cg ^ 2 with hMXdef
  have hMX : ∀ s ∈ Icc B.tIn B.τ, ‖R.Xt s‖ ≤ MX := Xt_le_gauge p R K' hS hG
  have hMX1 : 1 ≤ MX := by rw [hMXdef]; exact one_le_pow₀ hg1
  have hP1 : 1 ≤ K'.P := K'.P_one
  have hPg : K'.P ≤ p.gauge Cg := hG.P
  have hL1 : 1 ≤ L := hP1.trans hbg.P_le
  have hP2L : K'.P ^ 2 ≤ L := hbg.P2_le
  have hσ0 : 0 ≤ B.sigma κ := Real.sqrt_nonneg _
  have hbbar : 0 ≤ bbar := by
    have h := hamp 0 (Nat.zero_le _) t₁ (left_mem_Icc.2 hab.le)
    rw [pow_zero, mul_one] at h
    exact (norm_nonneg _).trans h
  set L' : ℝ := L + bbar * B.sigma κ
  have hLL' : L ≤ L' := le_add_of_nonneg_right (mul_nonneg hbbar hσ0)
  have hL'0 : 0 ≤ L' := by linarith
  have hlam1 : 1 ≤ lamPow p 1 := by
    unfold lamPow
    exact Real.one_le_rpow (by linarith [hG.N_ge, Real.add_one_le_exp (1 : ℝ)])
     (by have := p.β_pos; positivity)
  have hlogc : 1 ≤ Real.log p.N ^ c := Real.one_le_rpow hlog (by linarith)
  set Λ₁ : ℝ := c₁ * Real.log p.N ^ c₁ * lamPow p 1 with hΛ₁
  set R₁ : ℝ := c₁ * L' with hR₁
  set Λ₂ : ℝ := 2 * MX * K'.P with hΛ₂
  set R₂ : ℝ := L + K'.P ^ 2 with hR₂
  set Λ₃ : ℝ := 432 * c₃ ^ 18 * 4 ^ (2 * K + 2) * (2 * MX * K'.P) with hΛ₃
  set R₃ : ℝ := 18 * c₃ ^ 12 * (L + K'.P ^ 2) with hR₃
  set Λ : ℝ := max Λ₁ (max Λ₂ Λ₃)
  set Rr : ℝ := max R₁ (max R₂ R₃)
  have hlogc1 : 1 ≤ Real.log p.N ^ c₁ := Real.one_le_rpow hlog (by linarith)
  have hΛ₁1 : 1 ≤ Λ₁ := by
    rw [hΛ₁]
    calc (1 : ℝ) = 1 * 1 * 1 := by ring
      _ ≤ c₁ * Real.log p.N ^ c₁ * lamPow p 1 :=
        mul_le_mul (mul_le_mul (by linarith) hlogc1 zero_le_one (by linarith))
          hlam1 zero_le_one (by positivity)
  have hΛ1 : 1 ≤ Λ := hΛ₁1.trans (le_max_left _ _)
  have hΛ0 : 0 ≤ Λ := zero_le_one.trans hΛ1
  have hΛ₁0 : 0 ≤ Λ₁ := zero_le_one.trans hΛ₁1
  have hΛ₂0 : 0 ≤ Λ₂ := by rw [hΛ₂]; positivity
  have hΛ₃0 : 0 ≤ Λ₃ := by rw [hΛ₃]; positivity
  have hΛ₁Λ : Λ₁ ≤ Λ := le_max_left _ _
  have hΛ₂Λ : Λ₂ ≤ Λ := (le_max_left _ _).trans (le_max_right _ _)
  have hΛ₃Λ : Λ₃ ≤ Λ := (le_max_right _ _).trans (le_max_right _ _)
  have hR₁0 : 0 ≤ R₁ := by rw [hR₁]; positivity
  have hR₂0 : 0 ≤ R₂ := by rw [hR₂]; positivity
  have hR₃0 : 0 ≤ R₃ := by rw [hR₃]; positivity
  have hR₁R : R₁ ≤ Rr := le_max_left _ _
  have hR₂R : R₂ ≤ Rr := (le_max_left _ _).trans (le_max_right _ _)
  have hR₃R : R₃ ≤ Rr := (le_max_right _ _).trans (le_max_right _ _)
  have hRr0 : 0 ≤ Rr := hR₁0.trans hR₁R
  have hc0 : 0 ≤ c := by linarith
  have hRr : Rr ≤ 36 * c ^ 13 * L' := by
    have hc12 : 1 ≤ c ^ 12 := one_le_pow₀ (by linarith)
    have h36 : (2 : ℝ) ≤ 36 * c ^ 12 * c :=
      calc (2 : ℝ) = 1 * 1 * 2 := by norm_num
        _ ≤ 36 * c ^ 12 * c :=
          mul_le_mul (mul_le_mul (by norm_num) hc12 (by norm_num) (by norm_num)) hc2 (by norm_num)
              (by positivity)
    have h1 : R₁ ≤ 36 * c ^ 13 * L' := by
      rw [hR₁]
      calc c₁ * L' ≤ c * L' := mul_le_mul_of_nonneg_right hc1c hL'0
        _ = 1 * c * L' := by ring
        _ ≤ 36 * c ^ 12 * c * L' :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
              (hc12.trans (le_mul_of_one_le_left (by positivity) (by norm_num))) hc0) hL'0
        _ = 36 * c ^ 13 * L' := by ring
    have h2 : R₂ ≤ 36 * c ^ 13 * L' := by
      rw [hR₂]
      calc L + K'.P ^ 2 ≤ 2 * L' := by linarith
        _ ≤ 36 * c ^ 12 * c * L' := mul_le_mul_of_nonneg_right h36 hL'0
        _ = 36 * c ^ 13 * L' := by ring
    have h3 : R₃ ≤ 36 * c ^ 13 * L' := by
      rw [hR₃]
      have hc312 : c₃ ^ 12 ≤ c ^ 12 := pow_le_pow_left₀ (by linarith) hc3c 12
      have hc1' : (1 : ℝ) ≤ c := by linarith
      calc 18 * c₃ ^ 12 * (L + K'.P ^ 2) ≤ 18 * c ^ 12 * (2 * L') :=
            mul_le_mul (mul_le_mul_of_nonneg_left hc312 (by norm_num)) (by linarith) (by positivity)
              (by positivity)
        _ = 36 * c ^ 12 * 1 * L' := by ring
        _ ≤ 36 * c ^ 12 * c * L' :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc1' (by positivity)) hL'0
        _ = 36 * c ^ 13 * L' := by ring
    exact max_le h1 (max_le h2 h3)
  set ag : ℝ → ℝ := fun t ↦
      |B.nu κ p.N * l| * (c * Real.log p.N ^ c * |envScale p R n t|) with hagdef
  set aφ : ℝ → ℝ := fun t ↦ (l : ℝ) * ‖R.xiN t‖ with haφdef
  set ρr : ℝ → ℝ := fun t ↦ (p.N ^ 2 * (l : ℝ) ^ 2 * ‖R.xiN t‖ ^ 2)⁻¹ with hρrdef
  set E : ℝ → ℝ := fun t ↦ p.N * l * ‖R.xiN t‖ with hEdef
  set ρ : ℝ := 2 * (p.gammaStar * p.ell)
  set G : ℝ := 2 * 4 ^ K * Λ with hGdef
  set S : ℝ → ℝ := fun t ↦ ∑ k ∈ Finset.range (K + 1), parANodeSize c p.N Λ ag aφ ρr k t
  set S' : ℝ → ℝ := fun t ↦ ∑ k ∈ Finset.range K,
      parANodeSize c p.N Λ ag aφ ρr (k + 1) t with hS'def
  have hxi := h₄ p hβ hN4 R K' Nprev hG hS
  have hgω :=
    (h₁ p hβ hN1 R K' Nprev hG hS hA i L hbg t₁ bbar ht₁ ht₁τ hamp n hn hnM l q (2 * K + 2)
    (by have := Nat.zero_le ((p.M - n) * (2 * p.M + 2)); omega)).2
  obtain ⟨-, hξs, -, hξrows, hdX⟩ :=
    h₂ p hβ hN2 R K' Nprev hG hS hA i L hbg t₁ bbar ht₁ ht₁τ hamp MX hMX hMX1
  obtain ⟨_, hgsne, hrl⟩ :=
    h₃ p hβ hN3 R K' Nprev hG hS hA i L hbg t₁ bbar ht₁ ht₁τ hamp MX hMX hMX1
  have hth : 0 < p.thetaSeed := p.thetaSeed_pos
  have henv : ∀ t ∈ Icc t₁ B.τ, 0 ≤ envScale p R n t := fun t ht ↦ by
    unfold envScale
    exact mul_nonneg (mul_nonneg (hA t (hJsub ht)).1 hth.le) (Real.rpow_nonneg hNpos.le _)
  have hag0 : ∀ t, 0 ≤ ag t := fun t ↦ by positivity
  have haφ0 : ∀ t, 0 ≤ aφ t := fun t ↦ by change 0 ≤ (l : ℝ) * ‖R.xiN t‖; positivity
  have hρr0 : ∀ t, 0 ≤ ρr t := fun t ↦ by
    change 0 ≤ (p.N ^ 2 * (l : ℝ) ^ 2 * ‖R.xiN t‖ ^ 2)⁻¹; positivity
  have hgω' : NodeTimeRows (Icc t₁ B.τ) ((piece Pr p R Nprev n).om.g l q) (i + 1) (1 + 1 + 2 * K)
      (fun j m t ↦ ag t * Λ ^ m * (rowG c j * Rr ^ j)) := by
    refine nodeRows_mono hgω le_rfl (by omega) fun j _ m _ t ht ↦ ?_
    have he := henv t ht
    have hlog1 : Real.log p.N ^ c₁ ≤ Real.log p.N ^ c := Real.rpow_le_rpow_of_exponent_le hlog hc1c
    have hpre : c₁ * Real.log p.N ^ c₁ * envScale p R n t ≤
        c * Real.log p.N ^ c * envScale p R n t :=
      mul_le_mul_of_nonneg_right (mul_le_mul hc1c hlog1 (by positivity) hc0) he
    have hgr : (c₁ * Real.log p.N ^ c₁ * lamPow p 1) ^ m ≤ Λ ^ m := pow_le_pow_left₀ hΛ₁0 hΛ₁Λ m
    have hrt : rowG c₁ j * (c₁ * (L + bbar * B.sigma κ)) ^ j ≤ rowG c j * Rr ^ j :=
      mul_le_mul (timeRows_solOp_aux_rowG_mono (by linarith) hc1c j) (pow_le_pow_left₀ hR₁0 hR₁R j)
        (by positivity) (by unfold rowG; positivity)
    have h0 : 0 ≤ c₁ * Real.log p.N ^ c₁ * envScale p R n t := by positivity
    calc |B.nu κ p.N * ↑l| * (c₁ * Real.log p.N ^ c₁ * envScale p R n t *
        (c₁ * Real.log p.N ^ c₁ * lamPow p 1) ^ m *
          (rowG c₁ j * (c₁ * (L + bbar * B.sigma κ)) ^ j))
        ≤ |B.nu κ p.N * ↑l| * (c * Real.log p.N ^ c * envScale p R n t * Λ ^
          m * (rowG c j * Rr ^ j)) := by
          apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
          exact mul_le_mul (mul_le_mul hpre hgr (by positivity) ((h0).trans hpre)) hrt
            (by unfold rowG; positivity) (by positivity)
      _ = ag t * Λ ^ m * (rowG c j * Rr ^ j) := by simp only [hagdef]; rw [abs_of_nonneg he]; ring
  have hφd : ∀ d : Fin 2, NodeTimeRows (Icc t₁ B.τ) (fun t x ↦ pd d (phiL l (R.X t)) x) (i + 1)
      (1 + 1 + 2 * K)
      (fun j m t ↦ aφ t * Λ ^ m * (rowG c j * Rr ^ j)) := by
    intro d
    have h0 := nodeRows_const_mul hab (hdX (2 * K + 2) d) (l : ℝ)
    have h1 : NodeTimeRows (Icc t₁ B.τ) (fun t x ↦ (l : ℝ) * pd d (R.X t) x) (i + 1) (1 + 1 + 2 * K)
        (fun j m t ↦ aφ t * Λ ^ m * (rowG c j * Rr ^ j)) := by
      refine nodeRows_mono h0 le_rfl (by omega) fun j _ m _ t _ ↦ ?_
      rw [abs_of_nonneg (Nat.cast_nonneg l)]
      have hgr : (2 * MX * K'.P) ^ m ≤ Λ ^ m := pow_le_pow_left₀ hΛ₂0 hΛ₂Λ m
      have hrt : rowG c₂ j * (L + K'.P ^ 2) ^ j ≤ rowG c j * Rr ^ j :=
        mul_le_mul (timeRows_solOp_aux_rowG_mono (by linarith) hc2c j)
          (pow_le_pow_left₀ hR₂0 hR₂R j)
          (by positivity) (by unfold rowG; positivity)
      calc (l : ℝ) * (‖R.xiN t‖ * (2 * MX * K'.P) ^ m * (rowG c₂ j * (L + K'.P ^ 2) ^ j))
          ≤ (l : ℝ) * (‖R.xiN t‖ * Λ ^ m * (rowG c j * Rr ^ j)) := by
            apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg l)
            exact mul_le_mul (mul_le_mul_of_nonneg_left hgr (norm_nonneg _)) hrt
                (by unfold rowG; positivity) (by positivity)
        _ = aφ t * Λ ^ m * (rowG c j * Rr ^ j) := by simp only [haφdef]; ring
    refine shearDecomp_node_rows_aux_congr h1 fun t ht x ↦ ?_
    exact ((shearDecomp_node_rows_aux_phiL l (R.X t) (hxi t (hJsub ht)).2.2.2.1 d x).1).symm
  have hr : NodeTimeRows (Icc t₁ B.τ) (fun t x ↦ (p.N ^ 2 * gradSq (phiL l (R.X t)) x)⁻¹) (i + 1)
      (1 + 1 + 2 * K)
      (fun j m t ↦ ρr t * Λ ^ m * (rowG c j * Rr ^ j)) := by
    have h0 := hrl l hl (2 * K + 2)
    refine nodeRows_mono h0 le_rfl (by omega) fun j _ m _ t _ ↦ ?_
    have hgr : (432 * c₃ ^ 18 * 4 ^ (2 * K + 2) * (2 * MX * K'.P)) ^ m ≤ Λ ^ m :=
      pow_le_pow_left₀ hΛ₃0 hΛ₃Λ m
    have hrt : rowG c₃ j * (18 * c₃ ^ 12 * (L + K'.P ^ 2)) ^ j ≤ rowG c j * Rr ^ j :=
      mul_le_mul (timeRows_solOp_aux_rowG_mono (by linarith) hc3c j) (pow_le_pow_left₀ hR₃0 hR₃R j)
        (by positivity) (by unfold rowG; positivity)
    change (p.N ^ 2 * (l : ℝ) ^ 2 * ‖R.xiN t‖ ^ 2)⁻¹ *
        (432 * c₃ ^ 18 * 4 ^ (2 * K + 2) * (2 * MX * K'.P)) ^ m *
        (rowG c₃ j * (18 * c₃ ^ 12 * (L + K'.P ^ 2)) ^ j) ≤ ρr t * Λ ^ m * (rowG c j * Rr ^ j)
    simp only [hρrdef]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hgr (by positivity)) hrt
        (by unfold rowG; positivity) (by positivity)
  have hγ1 : 1 ≤ p.gammaStar := by
    unfold LayerParams.gammaStar
    have h1 := hG.psi0_pos; have h2 := hG.psi0_le
    rw [le_div_iff₀ h1]; linarith
  have hℓpos : 0 < p.ell := p.ell_pos
  have hρ : 0 < ρ := by positivity
  have hφs : ∀ t ∈ Icc t₁ B.τ, ContDiffOn ℝ ∞ (phiL l (R.X t)) (Metric.ball 0 ρ) := fun t ht ↦
    (contDiff_const.mul (hxi t (hJsub ht)).2.2.2.1).contDiffOn
  have hgs : ∀ t ∈ Icc t₁ B.τ,
      ContDiffOn ℝ ∞ ((piece Pr p R Nprev n).om.g l q t) (Metric.ball 0 ρ) := fun t ht ↦
    ((hxi t (hJsub ht)).2.2.2.2.2.2 n hn l q).1.contDiffOn
  have hne : ∀ t ∈ Icc t₁ B.τ, ∀ x ∈ Metric.ball (0 : R2) ρ,
      p.N ^ 2 * gradSq (phiL l (R.X t)) x ≠ 0 := by
    intro t ht x hx
    rw [(shearDecomp_node_rows_aux_phiL l (R.X t) (hxi t (hJsub ht)).2.2.2.1 0 x).2]
    have := hgsne t ht x hx
    positivity
  have hglue := nodeRows_parAK_of_rows hab hc2 hΛ1 hRr0 hNpos.le (ag := ag) (aφ := aφ)
      (ρr := ρr) hag0 haφ0 hρr0 hρ hφs hgs hne
    (K := K) (mt := 1) hgω' (hφd 0) (hφd 1) hr
  obtain ⟨_, ⟨hKre, hKim⟩, ⟨hKDre, hKDim⟩, hAKs⟩ := hglue
  have hG1 : 1 ≤ G := by
    rw [hGdef]
    have h4K : (1 : ℝ) ≤ 4 ^ K := one_le_pow₀ (by norm_num)
    calc (1 : ℝ) = 1 * 1 * 1 := by norm_num
      _ ≤ 2 * 4 ^ K * Λ := mul_le_mul (mul_le_mul (by norm_num) h4K zero_le_one (by norm_num)) hΛ1
          zero_le_one (by positivity)
  have hG0 : 0 ≤ G := zero_le_one.trans hG1
  have hsize0 : ∀ (k : ℕ) (t : ℝ), 0 ≤ parANodeSize c p.N Λ ag aφ ρr k t := by
    intro k t
    induction k with
    | zero => change 0 ≤ 3 * c ^ 6 * ag t * ρr t; have := hag0 t; have := hρr0 t; positivity
    | succ k ih =>
      change 0 ≤ 6 * c ^ 6 * ρr t * parANodeSize c p.N Λ ag aφ ρr k t * (2 * 4 ^ k * Λ) *
          (2 * 4 ^ k * Λ + 9 * c ^ 6 * p.N * aφ t)
      have := hρr0 t; have := haφ0 t; positivity
  have hS0 : ∀ t, 0 ≤ S t := fun t ↦ Finset.sum_nonneg fun k _ ↦ hsize0 k t
  have hS'0 : ∀ t, 0 ≤ S' t := fun t ↦ Finset.sum_nonneg fun k _ ↦ hsize0 (k + 1) t
  have hξlb : ∀ t ∈ Icc t₁ B.τ, (1 / 2 : ℝ) ≤ ‖R.xiN t‖ := by
    intro t ht
    have h1 := (hS.stretch t (hJsub ht)).1
    have h2 : (2 : ℝ) ^ (-(1 : ℝ)) ≤ (2 : ℝ) ^ (-(1 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    rw [Real.rpow_neg_one] at h2
    have : (2 : ℝ)⁻¹ = 1 / 2 := by norm_num
    linarith
  have he2 : (2 : ℝ) ≤ Real.exp 1 := by have := Real.add_one_le_exp (1 : ℝ); linarith
  have hNe : Real.exp 1 ≤ p.N := hG.N_ge
  have hE2 : ∀ t ∈ Icc t₁ B.τ, p.N * l ≤ 2 * E t := by
    intro t ht
    change p.N * l ≤ 2 * (p.N * l * ‖R.xiN t‖)
    have h0 : 0 ≤ p.N * l := by positivity
    have h1 := mul_le_mul_of_nonneg_left (hξlb t ht) h0
    linarith
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast hl
  have hE1 : ∀ t ∈ Icc t₁ B.τ, 1 ≤ E t := by
    intro t ht
    have h1 := hE2 t ht
    have h2 : 2 ≤ p.N * l :=
      calc (2 : ℝ) ≤ p.N := he2.trans hNe
        _ = p.N * 1 := (mul_one _).symm
        _ ≤ p.N * l := mul_le_mul_of_nonneg_left hl1 hNpos.le
    linarith
  have hE0 : ∀ t ∈ Icc t₁ B.τ, 0 < E t := fun t ht ↦ zero_lt_one.trans_le (hE1 t ht)
  have hGle : G ≤ 2 * 4 ^ K *
      (432 * c ^ 19 * 4 ^ (2 * K + 3) * Real.log p.N ^ c * p.gauge Cg ^ 3 * lamPow p 1) := by
    rw [hGdef]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hg3 : p.gauge Cg ^ 2 * K'.P ≤ p.gauge Cg ^ 3 :=
      calc p.gauge Cg ^ 2 * K'.P ≤ p.gauge Cg ^ 2 * p.gauge Cg := mul_le_mul_of_nonneg_left hPg
            (by positivity)
        _ = p.gauge Cg ^ 3 := by ring
    have hg31 : 1 ≤ p.gauge Cg ^ 3 := one_le_pow₀ hg1
    have hc19 : c ≤ c ^ 19 := le_self_pow₀ (by linarith) (by norm_num)
    have hc18 : c₃ ^ 18 ≤ c ^ 19 :=
      (pow_le_pow_left₀ (by linarith) hc3c 18).trans (pow_le_pow_right₀ (by linarith) (by norm_num))
    have h4 : (1 : ℝ) ≤ 4 ^ (2 * K + 3) := one_le_pow₀ (by norm_num)
    have hlogc1' : Real.log p.N ^ c₁ ≤ Real.log p.N ^ c :=
      Real.rpow_le_rpow_of_exponent_le hlog hc1c
    set B₀ : ℝ := 432 * c ^ 19 * 4 ^ (2 * K + 3) * Real.log p.N ^ c * p.gauge Cg ^ 3 *
        lamPow p 1 with hB₀
    have hlam10 : 0 ≤ lamPow p 1 := by linarith
    have hB1 : Λ₁ ≤ B₀ := by
      rw [hΛ₁, hB₀]
      have h0 : 0 ≤ Real.log p.N ^ c₁ := by linarith
      have hX : c₁ * Real.log p.N ^ c₁ * lamPow p 1 ≤ c ^ 19 * Real.log p.N ^ c * lamPow p 1 :=
        mul_le_mul_of_nonneg_right (mul_le_mul (hc1c.trans hc19) hlogc1' h0 (by positivity)) hlam10
      have hW : (1 : ℝ) ≤ 432 * 4 ^ (2 * K + 3) * p.gauge Cg ^ 3 :=
        one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by norm_num) h4) hg31
      calc c₁ * Real.log p.N ^ c₁ * lamPow p 1 ≤ c ^ 19 * Real.log p.N ^ c * lamPow p 1 := hX
        _ ≤ c ^ 19 * Real.log p.N ^ c * lamPow p 1 * (432 * 4 ^ (2 * K + 3) * p.gauge Cg ^ 3) :=
            le_mul_of_one_le_right (by positivity) hW
        _ = 432 * c ^ 19 * 4 ^ (2 * K + 3) * Real.log p.N ^ c * p.gauge Cg ^ 3 *
            lamPow p 1 := by ring
    have hc191 : (1 : ℝ) ≤ c ^ 19 := one_le_pow₀ (by linarith)
    have hB2 : Λ₂ ≤ B₀ := by
      rw [hΛ₂, hB₀, hMXdef]
      have hW : (1 : ℝ) ≤ 216 * c ^ 19 * 4 ^ (2 * K + 3) * Real.log p.N ^ c * lamPow p 1 :=
        one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
          (one_le_mul_of_one_le_of_one_le (by linarith [hc191]) h4) hlogc) hlam1
      calc 2 * p.gauge Cg ^ 2 * K'.P = 2 * (p.gauge Cg ^ 2 * K'.P) := by ring
        _ ≤ 2 * p.gauge Cg ^ 3 := by linarith [hg3]
        _ ≤ 2 * p.gauge Cg ^ 3 * (216 * c ^ 19 * 4 ^ (2 * K + 3) * Real.log p.N ^ c * lamPow p 1) :=
            le_mul_of_one_le_right (by positivity) hW
        _ = 432 * c ^ 19 * 4 ^ (2 * K + 3) * Real.log p.N ^ c * p.gauge Cg ^ 3 *
            lamPow p 1 := by ring
    have hB3 : Λ₃ ≤ B₀ := by
      rw [hΛ₃, hB₀, hMXdef]
      have hW : (1 : ℝ) ≤ 2 * Real.log p.N ^ c * lamPow p 1 :=
        one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by norm_num) hlogc) hlam1
      have h43 : (4 : ℝ) ^ (2 * K + 3) = 4 ^ (2 * K + 2) * 4 := by rw [pow_succ]
      calc 432 * c₃ ^ 18 * 4 ^ (2 * K + 2) * (2 * p.gauge Cg ^ 2 * K'.P)
          = (432 * 4 ^ (2 * K + 2) * 2) * c₃ ^ 18 * (p.gauge Cg ^ 2 * K'.P) := by ring
        _ ≤ (432 * 4 ^ (2 * K + 2) * 2) * c ^ 19 * p.gauge Cg ^ 3 :=
            mul_le_mul (mul_le_mul_of_nonneg_left hc18 (by positivity)) hg3 (by positivity)
              (by positivity)
        _ ≤ (432 * 4 ^ (2 * K + 2) * 2) * c ^ 19 * p.gauge Cg ^ 3 *
            (2 * Real.log p.N ^ c * lamPow p 1) :=
            le_mul_of_one_le_right (by positivity) hW
        _ = 432 * c ^ 19 * 4 ^ (2 * K + 3) * Real.log p.N ^ c * p.gauge Cg ^ 3 * lamPow p 1 := by
          rw [h43]; ring
    exact max_le hB1 (max_le hB2 hB3)
  have hxieq : ∀ t (a : Fin 2), ((l : ℝ) • R.xi p.N t) a = (l : ℝ) * p.N * R.xiN t a := by
    intro t a
    change (l : ℝ) * (p.N • R.xiN t) a = _
    rw [PiLp.smul_apply, smul_eq_mul]; ring
  have heta : ∀ t ∈ Icc t₁ B.τ, ∀ a : Fin 2, |((l : ℝ) • R.xi p.N t) a| ≤ E t := by
    intro t _ a
    rw [hxieq, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (l : ℝ) * p.N)]
    have h1 : |R.xiN t a| ≤ ‖R.xiN t‖ := by
      rw [← Real.norm_eq_abs]; exact PiLp.norm_apply_le (R.xiN t) a
    change (l : ℝ) * p.N * |R.xiN t a| ≤ p.N * l * ‖R.xiN t‖
    calc (l : ℝ) * p.N * |R.xiN t a| ≤
          (l : ℝ) * p.N * ‖R.xiN t‖ := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = p.N * l * ‖R.xiN t‖ := by ring
  have hetaRows : ∀ a : Fin 2,
      NodeTimeRows (Icc t₁ B.τ) (fun t _ ↦ ((l : ℝ) • R.xi p.N t) a) (i + 1) 0
      (fun j m t ↦ E t * (1 : ℝ) ^ m * (rowG c j * Rr ^ j)) := by
    intro a
    have hcomp := fun j t (ht : t ∈ Icc t₁ B.τ) ↦
        xiShear_timeRows_aux_comp hab (fun s ↦ R.xiN s) hξs a j t ht
    have hsm : ContDiffOn ℝ ∞ (fun s ↦ R.xiN s a) (Icc t₁ B.τ) :=
      (hcomp 0 t₁ (left_mem_Icc.2 hab.le)).1
    have hrow : ∀ j ≤ i + 1, ∀ t ∈ Icc t₁ B.τ,
        |iteratedDerivWithin j (fun s ↦ R.xiN s a) (Icc t₁ B.τ) t| ≤
        ‖R.xiN t‖ * (rowG c₂ j * L ^ j) := by
      intro j hj t ht
      rw [(hcomp j t ht).2.2.1]
      calc |(iteratedDerivWithin j (fun s ↦ R.xiN s) (Icc t₁ B.τ) t) a|
          ≤ ‖iteratedDerivWithin j (fun s ↦ R.xiN s) (Icc t₁ B.τ) t‖ := by
            rw [← Real.norm_eq_abs]; exact PiLp.norm_apply_le _ a
        _ ≤ rowG c₂ j * L ^ j * ‖R.xiN t‖ := hξrows j hj t ht
        _ = _ := by ring
    have h0 := shearDecomp_node_rows_aux_tfam hsm (fun t ↦ norm_nonneg (R.xiN t))
        (by linarith : (0 : ℝ) ≤ c₂) (by linarith : (0 : ℝ) ≤ L) hrow
    have h1 := nodeRows_const_mul hab h0 ((l : ℝ) * p.N)
    have h2 : NodeTimeRows (Icc t₁ B.τ) (fun t _ ↦ (l : ℝ) * p.N * R.xiN t a) (i + 1) 0
        (fun j m t ↦ E t * (1 : ℝ) ^ m * (rowG c j * Rr ^ j)) := by
      refine shearDecomp_node_rows_aux_regrade hc₂ hc2c (af := fun t ↦ |(l : ℝ) * p.N| * ‖R.xiN t‖)
        (fun t ↦ by positivity) (fun t _ ↦ le_of_eq ?_) zero_le_one le_rfl (by linarith)
          ((show L ≤ R₂ by rw [hR₂]; linarith only [sq_nonneg K'.P]).trans hR₂R)
        (nodeRows_mono h1 le_rfl le_rfl fun j _ m _ t _ ↦ le_of_eq (by ring))
      change |(l : ℝ) * p.N| * ‖R.xiN t‖ = p.N * l * ‖R.xiN t‖
      rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ (l : ℝ) * p.N)]; ring
    exact shearDecomp_node_rows_aux_congr h2 fun t _ _ ↦ (hxieq t a).symm
  have hsizes : ∀ t ∈ Icc t₁ B.τ,
      S t ≤ ((K : ℝ) + 1) * (1 + 60 * c ^ 12 * (G ^ 2 / E t)) ^ K *
        (3 * c ^ 6 * (|B.nu κ p.N * l| * (c * Real.log p.N ^ c * envScale p R n t)) / E t ^ 2) ∧
      S' t ≤ ((K : ℝ) + 1) * (1 + 60 * c ^ 12 * (G ^ 2 / E t)) ^ K * (60 * c ^ 12 * (G ^ 2 / E t)) *
        (3 * c ^ 6 * (|B.nu κ p.N * l| * (c * Real.log p.N ^ c * envScale p R n t)) / E t ^ 2) := by
    intro t ht
    have hEt := hE0 t ht; have hE1t := hE1 t ht
    set ε : ℝ := 60 * c ^ 12 * (G ^ 2 / E t) with hεdef
    have hε0 : 0 ≤ ε := by positivity
    set s0 : ℝ := 3 * c ^ 6 * (|B.nu κ p.N * l| * (c * Real.log p.N ^ c * envScale p R n t)) /
        E t ^ 2 with hs0def
    have hs0eq : parANodeSize c p.N Λ ag aφ ρr 0 t = s0 := by
      change 3 * c ^ 6 * ag t * ρr t = s0
      simp only [hagdef, hρrdef, hs0def, hEdef]
      rw [abs_of_nonneg (henv t ht), div_eq_mul_inv]
      ring
    have hs00 : 0 ≤ s0 := hs0eq ▸ hsize0 0 t
    have hρE : ρr t = (E t ^ 2)⁻¹ := by simp only [hρrdef, hEdef]; ring
    have hNaφ : p.N * aφ t = E t := by simp only [haφdef, hEdef]; ring
    have hstep : ∀ k, k + 1 ≤ K → parANodeSize c p.N Λ ag aφ ρr (k + 1) t ≤
        ε * parANodeSize c p.N Λ ag aφ ρr k t := by
      intro k hk
      have hGk : 2 * 4 ^ k * Λ ≤ G := by
        rw [hGdef]
        exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left
              (pow_le_pow_right₀ (by norm_num) (by omega)) (by norm_num)) hΛ0
      have hsk := hsize0 k t
      change 6 * c ^ 6 * ρr t * parANodeSize c p.N Λ ag aφ ρr k t * (2 * 4 ^ k * Λ) *
          (2 * 4 ^ k * Λ + 9 * c ^ 6 * p.N * aφ t) ≤ _
      rw [hρE, show 9 * c ^ 6 * p.N * aφ t = 9 * c ^ 6 * E t by rw [← hNaφ]; ring]
      have hc6 : 1 ≤ c ^ 6 := one_le_pow₀ (by linarith)
      have h1 : (2 * 4 ^ k * Λ) * (2 * 4 ^ k * Λ + 9 * c ^ 6 * E t) ≤ G * (G + 9 * c ^ 6 * E t) :=
        mul_le_mul hGk (by linarith) (by positivity) hG0
      have h2 : G * (G + 9 * c ^ 6 * E t) ≤ 10 * c ^ 6 * G ^ 2 * E t := by
        have hGG : G ≤ G ^ 2 :=
          calc G = G * 1 := (mul_one G).symm
            _ ≤ G * G := mul_le_mul_of_nonneg_left hG1 hG0
            _ = G ^ 2 := (sq G).symm
        have hA : G ^ 2 ≤ G ^ 2 * E t := le_mul_of_one_le_right (sq_nonneg G) hE1t
        have hB : G ^ 2 * E t ≤ c ^ 6 * (G ^ 2 * E t) := le_mul_of_one_le_left (by positivity) hc6
        have hC : 9 * c ^ 6 * (G * E t) ≤ 9 * c ^ 6 * (G ^ 2 * E t) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hGG hEt.le) (by positivity)
        nlinarith only [hA, hB, hC]
      have hE2' : (E t ^ 2)⁻¹ * (10 * c ^ 6 * G ^ 2 * E t) = 10 * c ^ 6 * (G ^ 2 / E t) := by
        field_simp
      calc 6 * c ^ 6 * (E t ^ 2)⁻¹ * parANodeSize c p.N Λ ag aφ ρr k t * (2 * 4 ^ k * Λ) * (2 * 4 ^
          k * Λ + 9 * c ^ 6 * E t)
          = 6 * c ^ 6 * parANodeSize c p.N Λ ag aφ ρr k t *
              ((E t ^ 2)⁻¹ * ((2 * 4 ^ k * Λ) * (2 * 4 ^ k * Λ + 9 * c ^ 6 * E t))) := by ring
        _ ≤ 6 * c ^ 6 * parANodeSize c p.N Λ ag aφ ρr k t *
            ((E t ^ 2)⁻¹ * (10 * c ^ 6 * G ^ 2 * E t)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (h1.trans h2) (by positivity))
              (by positivity)
        _ = ε * parANodeSize c p.N Λ ag aφ ρr k t := by rw [hE2', hεdef]; ring
    have hpow : ∀ k ≤ K, parANodeSize c p.N Λ ag aφ ρr k t ≤ ε ^ k * s0 := by
      intro k hk
      induction k with
      | zero => rw [hs0eq, pow_zero, one_mul]
      | succ k ih =>
        calc parANodeSize c p.N Λ ag aφ ρr (k + 1) t ≤
              ε * parANodeSize c p.N Λ ag aφ ρr k t := hstep k hk
          _ ≤ ε * (ε ^ k * s0) := mul_le_mul_of_nonneg_left (ih (by omega)) hε0
          _ = ε ^ (k + 1) * s0 := by ring
    have h1ε : 1 ≤ 1 + ε := by linarith
    have hbnd : ∀ k ≤ K, parANodeSize c p.N Λ ag aφ ρr k t ≤ (1 + ε) ^ K * s0 := by
      intro k hk
      refine (hpow k hk).trans (mul_le_mul_of_nonneg_right ?_ hs00)
      exact (pow_le_pow_left₀ hε0 (by linarith) k).trans (pow_le_pow_right₀ h1ε hk)
    have hbnd' : ∀ k, k + 1 ≤ K → parANodeSize c p.N Λ ag aφ ρr (k + 1) t ≤
        (1 + ε) ^ K * ε * s0 := by
      intro k hk
      calc parANodeSize c p.N Λ ag aφ ρr (k + 1) t ≤
            ε * parANodeSize c p.N Λ ag aφ ρr k t := hstep k hk
        _ ≤ ε * ((1 + ε) ^ K * s0) := mul_le_mul_of_nonneg_left (hbnd k (by omega)) hε0
        _ = (1 + ε) ^ K * ε * s0 := by ring
    constructor
    · show S t ≤ ((K : ℝ) + 1) * (1 + ε) ^ K * s0
      calc S t = ∑ k ∈ Finset.range (K + 1), parANodeSize c p.N Λ ag aφ ρr k t := rfl
        _ ≤ ∑ k ∈ Finset.range (K + 1), (1 + ε) ^ K * s0 :=
            Finset.sum_le_sum fun k hk ↦ hbnd k (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))
        _ = ((K : ℝ) + 1) * (1 + ε) ^ K * s0 := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
    · show S' t ≤ ((K : ℝ) + 1) * (1 + ε) ^ K * ε * s0
      have h0 : 0 ≤ (1 + ε) ^ K * ε * s0 := by positivity
      calc S' t = ∑ k ∈ Finset.range K, parANodeSize c p.N Λ ag aφ ρr (k + 1) t := rfl
        _ ≤ ∑ k ∈ Finset.range K, (1 + ε) ^ K * ε * s0 :=
            Finset.sum_le_sum fun k hk ↦ hbnd' k (Nat.succ_le_of_lt (Finset.mem_range.1 hk))
        _ = (K : ℝ) * ((1 + ε) ^ K * ε * s0) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ ≤ ((K : ℝ) + 1) * ((1 + ε) ^ K * ε * s0) := mul_le_mul_of_nonneg_right (by linarith) h0
        _ = ((K : ℝ) + 1) * (1 + ε) ^ K * ε * s0 := by ring
  refine ⟨G, Rr, S, S', E, hG1, hRr0, hRr, hS0, hS'0, fun t ↦ by
    positivity, hE1, hAKs, hGle, hE2, heta, fun t ht ↦ (hsizes t ht).1,
    fun t ht ↦ (hsizes t ht).2, hetaRows, fun w hw ↦ ⟨?_, ?_⟩, ?_, ?_⟩
  · exact shearDecomp_node_rows_aux_jet hab hS0 hc0 hG0 hRr0 hKre w hw
  · exact shearDecomp_node_rows_aux_jet hab hS0 hc0 hG0 hRr0 hKim w hw
  · exact nodeRows_mono (shearDecomp_node_rows_aux_jet hab hS'0 hc0 hG0 hRr0 hKDre [] (by simp))
        le_rfl le_rfl
      fun j _ m _ t _ ↦ le_of_eq (by simp [hS'def])
  · exact nodeRows_mono (shearDecomp_node_rows_aux_jet hab hS'0 hc0 hG0 hRr0 hKDim [] (by simp))
        le_rfl le_rfl
      fun j _ m _ t _ ↦ le_of_eq (by simp [hS'def])

/-- At the origin, the partial derivatives of first and second order of the real and imaginary parts
of a complex function smooth near the origin are those of the function. -/
theorem shearDecomp_node_rows_aux_pdC {S : Set R2} (hS : IsOpen S) (h0 : (0 : R2) ∈ S) {F : R2 → ℂ}
    (hF : ContDiffOn ℝ ∞ F S) (a b : Fin 2) :
    (pdC a (pdC b F) 0).re = iteratedPartialDeriv [a, b] (fun x ↦ (F x).re) 0 ∧
    (pdC a (pdC b F) 0).im = iteratedPartialDeriv [a, b] (fun x ↦ (F x).im) 0 ∧
    (pdC a F 0).re = iteratedPartialDeriv [a] (fun x ↦ (F x).re) 0 ∧
    (pdC a F 0).im = iteratedPartialDeriv [a] (fun x ↦ (F x).im) 0 := by
  obtain ⟨h1, h2⟩ := parA_node_recursion_aux_re_pdC2 hS hF a b h0
  have hd : DifferentiableAt ℝ F 0 :=
    (hF.differentiableOn (by simp) 0 h0).differentiableAt (hS.mem_nhds h0)
  obtain ⟨h3, h4⟩ := piece_smooth_auxReIm hd a
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [h1]; rfl
  · rw [h2]; rfl
  · rw [h3]; rfl
  · rw [h4]; rfl

/-- The arithmetic of `shearDecomp_node_rows`: under the size bounds of
`shearDecomp_node_rows_aux_AK` and three threshold conditions comparing powers of `Lg`, which stands
for `log N`, with powers of `N`, the size
`2 (S G² + 6 c ^ 6 E S G + 9 c ^ 12 E² S') rowG c j Rr ^ j` is at most a constant times
`L' ^ j N ^ (-(4β + β/2)) ν env`. -/
private theorem shearDecomp_node_rows_aux_absorb (c Cg β N Lg gg lam ν env L' G E S S' l Rr : ℝ)
    (K j : ℕ)
    (hc : 2 ≤ c) (hN : 1 ≤ N) (hLg : 1 ≤ Lg) (hgg' : gg = Lg ^ Cg) (hlam : lam = N ^ (2 * β))
    (hν : 0 ≤ ν) (henv : 0 ≤ env) (hG1 : 1 ≤ G) (hE1 : 1 ≤ E) (hl : 1 ≤ l) (hNl : N * l ≤ 2 * E)
    (hRr0 : 0 ≤ Rr) (hRr : Rr ≤ 36 * c ^ 13 * L')
    (hG : G ≤ 2 * 4 ^ K * (432 * c ^ 19 * 4 ^ (2 * K + 3) * Lg ^ c * gg ^ 3 * lam))
    (hS : S ≤ ((K : ℝ) + 1) * (1 + 60 * c ^ 12 * (G ^ 2 / E)) ^ K *
      (3 * c ^ 6 * (|ν * l| * (c * Lg ^ c * env)) / E ^ 2))
    (hS' : S' ≤ ((K : ℝ) + 1) * (1 + 60 * c ^ 12 * (G ^ 2 / E)) ^ K * (60 * c ^ 12 * (G ^ 2 / E)) *
      (3 * c ^ 6 * (|ν * l| * (c * Lg ^ c * env)) / E ^ 2))
    (hth1 : Lg ^ (3 * c + 6 * Cg) ≤ N ^ (1 - 17 / 2 * β))
    (hth2 : Lg ^ (2 * c + 6 * Cg + 1) ≤ N ^ (1 - 4 * β))
    (hth3 : 120 * c ^ 12 * (4 * 16 ^ K * (432 * c ^ 19 * 4 ^ (2 * K + 3)) ^ 2) ≤ Lg) :
    2 * (S * G ^ 2 + 6 * c ^ 6 * E * S * G + 9 * c ^ 12 * E ^ 2 * S') * (rowG c j * Rr ^ j) ≤
      (2 * (((K : ℝ) + 1) * 2 ^ K) * (1641 * c ^ 30) * (2 * c) *
        (4 * 16 ^ K * (432 * c ^ 19 * 4 ^ (2 * K + 3)) ^ 2) *
        rowG c j * (36 * c ^ 13) ^ j) * L' ^ j * N ^ (-(4 * β + β / 2)) * (ν * env) := by
  have hc1 : 1 ≤ c := by linarith
  have hc0 : 0 ≤ c := by linarith
  have hNpos : 0 < N := by linarith
  have hLg0 : 0 < Lg := by linarith
  have hE0 : 0 < E := by linarith
  have hl0 : 0 < l := by linarith
  have hG0 : 0 ≤ G := by linarith
  have hEne : E ≠ 0 := hE0.ne'
  have hNne : N ≠ 0 := hNpos.ne'
  have hlne : l ≠ 0 := hl0.ne'
  have hνl : |ν * l| = ν * l := abs_of_nonneg (mul_nonneg hν hl0.le)
  set a : ℝ := ν * l * (c * Lg ^ c * env) with hadef
  have hLgc : 1 ≤ Lg ^ c := Real.one_le_rpow hLg hc0
  have ha0 : 0 ≤ a := by rw [hadef]; positivity
  set D₀ : ℝ := 4 * 16 ^ K * (432 * c ^ 19 * 4 ^ (2 * K + 3)) ^ 2 with hD₀
  have hG2 : G ^ 2 ≤ D₀ * (Lg ^ (2 * c) * gg ^ 6 * N ^ (4 * β)) := by
    have hsq := pow_le_pow_left₀ hG0 hG 2
    have e1 : Lg ^ c * Lg ^ c = Lg ^ (2 * c) := by rw [← Real.rpow_add hLg0]; ring_nf
    have e2 : lam * lam = N ^ (4 * β) := by rw [hlam, ← Real.rpow_add hNpos]; ring_nf
    calc G ^ 2 ≤ (2 * 4 ^ K * (432 * c ^ 19 * 4 ^ (2 * K + 3) * Lg ^ c * gg ^ 3 * lam)) ^ 2 := hsq
      _ = 4 * 16 ^ K * (432 * c ^ 19 * 4 ^ (2 * K + 3)) ^ 2 *
          ((Lg ^ c * Lg ^ c) * gg ^ 6 * (lam * lam)) := by
          rw [show (16 : ℝ) = 4 ^ 2 by norm_num, ← pow_mul]; ring
      _ = D₀ * (Lg ^ (2 * c) * gg ^ 6 * N ^ (4 * β)) := by rw [e1, e2, hD₀]
  have hgg6 : gg ^ 6 = Lg ^ (6 * Cg) := by
    rw [hgg', ← Real.rpow_natCast, ← Real.rpow_mul hLg0.le]; push_cast; ring_nf
  have hEinv : G ^ 2 / E ≤ 2 * G ^ 2 / N := by
    rw [div_le_div_iff₀ hE0 hNpos]
    have h1 : G ^ 2 * N ≤ G ^ 2 * (N * l) := by
      nlinarith [mul_nonneg (mul_nonneg (pow_nonneg hG0 2) hNpos.le) (sub_nonneg.2 hl)]
    have h2 : G ^ 2 * (N * l) ≤ G ^ 2 * (2 * E) := mul_le_mul_of_nonneg_left hNl (pow_nonneg hG0 2)
    linarith
  set ε : ℝ := 60 * c ^ 12 * (G ^ 2 / E) with hεdef
  have hε0 : 0 ≤ ε := by positivity
  have hε1 : ε ≤ 1 := by
    have h1 : ε ≤ 120 * c ^ 12 * D₀ * (Lg ^ (2 * c) * gg ^ 6) * (N ^ (4 * β) / N) := by
      calc ε ≤ 60 * c ^ 12 * (2 * G ^ 2 / N) := mul_le_mul_of_nonneg_left hEinv (by positivity)
        _ = 120 * c ^ 12 * G ^ 2 / N := by ring
        _ ≤ 120 * c ^ 12 * (D₀ * (Lg ^ (2 * c) * gg ^ 6 * N ^ (4 * β))) / N := by
            apply div_le_div_of_nonneg_right _ hNpos.le
            exact mul_le_mul_of_nonneg_left hG2 (by positivity)
        _ = 120 * c ^ 12 * D₀ * (Lg ^ (2 * c) * gg ^ 6) * (N ^ (4 * β) / N) := by ring
    have h2 : Lg ^ (2 * c) * gg ^ 6 = Lg ^ (2 * c + 6 * Cg) := by rw [hgg6, ← Real.rpow_add hLg0]
    have h3 : N ^ (4 * β) / N = N ^ (4 * β - 1) := (Real.rpow_sub_one hNpos.ne' _).symm
    rw [h2, h3] at h1
    have h4 : 120 * c ^ 12 * D₀ * Lg ^ (2 * c + 6 * Cg) ≤ Lg ^ (2 * c + 6 * Cg + 1) := by
      have : 120 * c ^ 12 * D₀ ≤ Lg := by rw [hD₀]; exact hth3
      calc 120 * c ^ 12 * D₀ * Lg ^ (2 * c + 6 * Cg) ≤ Lg * Lg ^ (2 * c + 6 * Cg) :=
            mul_le_mul_of_nonneg_right this (Real.rpow_nonneg hLg0.le _)
        _ = Lg ^ (2 * c + 6 * Cg + 1) := by
          rw [Real.rpow_add hLg0 (2 * c + 6 * Cg) 1, Real.rpow_one]; ring
    have h5 : 0 ≤ N ^ (4 * β - 1) := Real.rpow_nonneg hNpos.le _
    calc ε ≤ 120 * c ^ 12 * D₀ * Lg ^ (2 * c + 6 * Cg) * N ^ (4 * β - 1) := h1
      _ ≤ Lg ^ (2 * c + 6 * Cg + 1) * N ^ (4 * β - 1) := mul_le_mul_of_nonneg_right h4 h5
      _ ≤ N ^ (1 - 4 * β) * N ^ (4 * β - 1) := mul_le_mul_of_nonneg_right hth2 h5
      _ = 1 := by rw [← Real.rpow_add hNpos, show (1 - 4 * β) + (4 * β - 1) =
          (0 : ℝ) by ring, Real.rpow_zero]
  set T : ℝ := ((K : ℝ) + 1) * (1 + ε) ^ K with hTdef
  have hT0 : 0 ≤ T := by positivity
  have hT : T ≤ ((K : ℝ) + 1) * 2 ^ K := by
    rw [hTdef]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) (by linarith) K) (by positivity)
  set s0 : ℝ := 3 * c ^ 6 * (|ν * l| * (c * Lg ^ c * env)) / E ^ 2 with hs0
  have hs0a : s0 = 3 * c ^ 6 * a / E ^ 2 := by rw [hs0, hνl, hadef]
  have hS1 : S ≤ T * s0 := hS
  have hS'1 : S' ≤ T * ε * s0 := by rw [hTdef, hεdef]; exact hS'
  have hGE0 : 0 ≤ G ^ 2 / E := by positivity
  have haGE : 0 ≤ a * (G ^ 2 / E) := mul_nonneg ha0 hGE0
  have hc6 : 1 ≤ c ^ 6 := one_le_pow₀ hc1
  have hc30_6 : c ^ 6 ≤ c ^ 30 := pow_le_pow_right₀ hc1 (by norm_num)
  have hc30_12 : c ^ 12 ≤ c ^ 30 := pow_le_pow_right₀ hc1 (by norm_num)
  have ht1 : S * G ^ 2 ≤ T * (3 * c ^ 6 * (a * (G ^ 2 / E))) := by
    have h1 : s0 * G ^ 2 ≤ 3 * c ^ 6 * (a * (G ^ 2 / E)) := by
      rw [hs0a]
      have : a * G ^ 2 / E ^ 2 ≤ a * G ^ 2 / E := by
        apply div_le_div_of_nonneg_left (by positivity) hE0 (by nlinarith only [hE1])
      calc 3 * c ^ 6 * a / E ^ 2 * G ^ 2 = 3 * c ^ 6 * (a * G ^ 2 / E ^ 2) := by ring
        _ ≤ 3 * c ^ 6 * (a * G ^ 2 / E) := mul_le_mul_of_nonneg_left this (by positivity)
        _ = 3 * c ^ 6 * (a * (G ^ 2 / E)) := by ring
    calc S * G ^ 2 ≤ T * s0 * G ^ 2 := mul_le_mul_of_nonneg_right hS1 (by positivity)
      _ = T * (s0 * G ^ 2) := by ring
      _ ≤ T * (3 * c ^ 6 * (a * (G ^ 2 / E))) := mul_le_mul_of_nonneg_left h1 hT0
  have ht2 : 6 * c ^ 6 * E * S * G ≤ T * (18 * c ^ 12 * (a * (G ^ 2 / E))) := by
    have h1 : E * s0 * G ≤ 3 * c ^ 6 * (a * (G ^ 2 / E)) := by
      rw [hs0a]
      have hGG : G ≤ G ^ 2 := by nlinarith only [hG1]
      calc E * (3 * c ^ 6 * a / E ^ 2) * G = 3 * c ^ 6 * (a * (G / E)) := by field_simp
        _ ≤ 3 * c ^ 6 * (a * (G ^ 2 / E)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hGG hE0.le) ha0)
              (by positivity)
    calc 6 * c ^ 6 * E * S * G ≤ 6 * c ^ 6 * E * (T * s0) * G := by
          have : 0 ≤ 6 * c ^ 6 * E := by positivity
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hS1 this) hG0
      _ = 6 * c ^ 6 * T * (E * s0 * G) := by ring
      _ ≤ 6 * c ^ 6 * T * (3 * c ^ 6 * (a * (G ^ 2 / E))) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = T * (18 * c ^ 12 * (a * (G ^ 2 / E))) := by ring
  have ht3 : 9 * c ^ 12 * E ^ 2 * S' ≤ T * (1620 * c ^ 30 * (a * (G ^ 2 / E))) := by
    have h1 : E ^ 2 * (ε * s0) = 60 * c ^ 12 * (3 * c ^ 6) * (a * (G ^ 2 / E)) := by grind
    calc 9 * c ^ 12 * E ^ 2 * S' ≤ 9 * c ^ 12 * E ^ 2 * (T * ε * s0) :=
          mul_le_mul_of_nonneg_left hS'1 (by positivity)
      _ = 9 * c ^ 12 * T * (E ^ 2 * (ε * s0)) := by ring
      _ = T * (1620 * (c ^ 12 * c ^ 6 * c ^ 12) * (a * (G ^ 2 / E))) := by rw [h1]; ring
      _ = T * (1620 * c ^ 30 * (a * (G ^ 2 / E))) := by ring
  have hQ : S * G ^ 2 + 6 * c ^ 6 * E * S * G + 9 * c ^ 12 * E ^ 2 * S' ≤
      T * (1641 * c ^ 30 * (a * (G ^ 2 / E))) := by
    have h : 3 * c ^ 6 + 18 * c ^ 12 + 1620 * c ^ 30 ≤ 1641 * c ^ 30 := by
      nlinarith only [hc6, hc30_6, hc30_12]
    calc S * G ^ 2 + 6 * c ^ 6 * E * S * G + 9 * c ^ 12 * E ^ 2 * S'
        ≤ T * (3 * c ^ 6 * (a * (G ^ 2 / E))) + T * (18 * c ^ 12 * (a * (G ^ 2 / E))) +
            T * (1620 * c ^ 30 * (a * (G ^ 2 / E))) := add_le_add (add_le_add ht1 ht2) ht3
      _ = T * ((3 * c ^ 6 + 18 * c ^ 12 + 1620 * c ^ 30) * (a * (G ^ 2 / E))) := by ring
      _ ≤ T * (1641 * c ^ 30 * (a * (G ^ 2 / E))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h haGE) hT0
  have haG : a * (G ^ 2 / E) ≤ 2 * c * ν * Lg ^ c * env * (G ^ 2 / N) := by
    have hE2 : G ^ 2 / E ≤ 2 * G ^ 2 / (N * l) := by
      rw [div_le_div_iff₀ hE0 (by positivity)]
      have h2 : G ^ 2 * (N * l) ≤ G ^ 2 * (2 * E) :=
        mul_le_mul_of_nonneg_left hNl (pow_nonneg hG0 2)
      linarith
    calc a * (G ^ 2 / E) ≤ a * (2 * G ^ 2 / (N * l)) := mul_le_mul_of_nonneg_left hE2 ha0
      _ = 2 * c * ν * Lg ^ c * env * (G ^ 2 / N) := by rw [hadef]; field_simp
  have hρ0 : 0 ≤ rowG c j := by unfold rowG; positivity
  have hRj : Rr ^ j ≤ (36 * c ^ 13) ^ j * L' ^ j := by
    rw [← mul_pow]; exact pow_le_pow_left₀ hRr0 hRr j
  have hGN : G ^ 2 / N ≤ D₀ * Lg ^ (3 * c + 6 * Cg - c) * N ^ (4 * β - 1) := by
    have h2 : Lg ^ (2 * c) * gg ^ 6 = Lg ^ (3 * c + 6 * Cg - c) := by
      rw [hgg6, ← Real.rpow_add hLg0]; ring_nf
    calc G ^ 2 / N ≤ D₀ * (Lg ^ (2 * c) * gg ^ 6 * N ^ (4 * β)) /
          N := div_le_div_of_nonneg_right hG2 hNpos.le
      _ = D₀ * (Lg ^ (2 * c) * gg ^ 6) * (N ^ (4 * β) / N) := by ring
      _ = D₀ * Lg ^ (3 * c + 6 * Cg - c) * N ^ (4 * β - 1) := by
        rw [h2, (Real.rpow_sub_one hNpos.ne' _).symm]
  have hpow : Lg ^ c * (Lg ^ (3 * c + 6 * Cg - c) * N ^ (4 * β - 1)) ≤ N ^ (-(4 * β + β / 2)) := by
    have e1 : Lg ^ c * Lg ^ (3 * c + 6 * Cg - c) = Lg ^ (3 * c + 6 * Cg) := by
      rw [← Real.rpow_add hLg0]; ring_nf
    have h5 : 0 ≤ N ^ (4 * β - 1) := Real.rpow_nonneg hNpos.le _
    calc Lg ^ c * (Lg ^ (3 * c + 6 * Cg - c) * N ^ (4 * β - 1)) =
          Lg ^ (3 * c + 6 * Cg) * N ^ (4 * β - 1) := by
          grind
      _ ≤ N ^ (1 - 17 / 2 * β) * N ^ (4 * β - 1) := mul_le_mul_of_nonneg_right hth1 h5
      _ = N ^ (-(4 * β + β / 2)) := by rw [← Real.rpow_add hNpos]; ring_nf
  set Cst : ℝ := 2 * (((K : ℝ) + 1) * 2 ^ K) * (1641 * c ^ 30) * (2 * c) * D₀ with hCst
  have hmain : 2 * (S * G ^ 2 + 6 * c ^ 6 * E * S * G + 9 * c ^ 12 * E ^ 2 * S') ≤
      Cst * (ν * env) * N ^ (-(4 * β + β / 2)) := by
    calc 2 * (S * G ^ 2 + 6 * c ^ 6 * E * S * G + 9 * c ^ 12 * E ^ 2 * S')
        ≤ 2 * (T * (1641 * c ^ 30 * (a * (G ^ 2 / E)))) := by linarith [hQ]
      _ ≤ 2 * (((K : ℝ) + 1) * 2 ^ K *
          (1641 * c ^ 30 * (2 * c * ν * Lg ^ c * env * (G ^ 2 / N)))) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          exact mul_le_mul hT (mul_le_mul_of_nonneg_left haG (by positivity)) (by positivity)
              (by positivity)
      _ = 2 * (((K : ℝ) + 1) * 2 ^ K) * (1641 * c ^ 30) * (2 * c) * (ν * env) *
          (Lg ^ c * (G ^ 2 / N)) := by ring
      _ ≤ 2 * (((K : ℝ) + 1) * 2 ^ K) * (1641 * c ^ 30) * (2 * c) * (ν * env) *
            (Lg ^ c * (D₀ * Lg ^ (3 * c + 6 * Cg - c) * N ^ (4 * β - 1))) := by
          apply mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hGN (by linarith))
              (by positivity)
      _ = Cst * (ν * env) * (Lg ^ c * (Lg ^ (3 * c + 6 * Cg - c) * N ^ (4 * β - 1))) := by
        rw [hCst]; ring
      _ ≤ Cst * (ν * env) * N ^ (-(4 * β + β / 2)) := mul_le_mul_of_nonneg_left hpow (by positivity)
  have hfin0 : 0 ≤ Cst * (ν * env) * N ^ (-(4 * β + β / 2)) := by positivity
  calc 2 * (S * G ^ 2 + 6 * c ^ 6 * E * S * G + 9 * c ^ 12 * E ^ 2 * S') * (rowG c j * Rr ^ j)
      ≤ (Cst * (ν * env) * N ^ (-(4 * β + β / 2))) * (rowG c j * ((36 * c ^ 13) ^ j * L' ^ j)) :=
        mul_le_mul hmain (mul_le_mul_of_nonneg_left hRj hρ0) (by positivity) hfin0
    _ = (2 * (((K : ℝ) + 1) * 2 ^ K) * (1641 * c ^ 30) * (2 * c) *
        (4 * 16 ^ K * (432 * c ^ 19 * 4 ^ (2 * K + 3)) ^ 2) *
        rowG c j * (36 * c ^ 13) ^ j) * L' ^ j * N ^ (-(4 * β + β / 2)) * (ν *
          env) := by rw [hCst, hD₀]; ring

/-- Node rows of one entry of the node part of the shear. If the real and imaginary parts of the
second jet, of the two first jets and of `(A_K - a₀)(0)` have node rows with sizes `S G²`, `S G` and
`S'`, and the components of `η` have size `E`, the combination `cϑ (...) - sϑ (...)` with
`|cϑ|, |sϑ| ≤ 1` has node rows `2 (S G² + 6 c ^ 6 E S G + 9 c ^ 12 E² S') 4 ^ m rowG c j Rr ^ j`. -/
theorem shearDecomp_node_rows_aux_H {a b : ℝ} (hab : a < b) {c : ℝ} (hc : 2 ≤ c) {jm : ℕ}
    {G Rr cϑ sϑ : ℝ}
    (hG : 0 ≤ G) (hRr : 0 ≤ Rr) (hcϑ : |cϑ| ≤ 1) (hsϑ : |sϑ| ≤ 1)
    (S S' E fAre fAim fBre fBim fCre fCim fDre fDim ηa ηb : ℝ → ℝ)
    (hS : ∀ t, 0 ≤ S t) (hS' : ∀ t, 0 ≤ S' t) (hE : ∀ t, 0 ≤ E t)
    (hAre : NodeTimeRows (Icc a b) (fun t _ ↦ fAre t) jm 0 (fun j m t ↦
      (S t * G ^ 2) * (1 : ℝ) ^ m * (rowG c j * Rr ^ j)))
    (hAim : NodeTimeRows (Icc a b) (fun t _ ↦ fAim t) jm 0 (fun j m t ↦
      (S t * G ^ 2) * (1 : ℝ) ^ m * (rowG c j * Rr ^ j)))
    (hBre : NodeTimeRows (Icc a b) (fun t _ ↦ fBre t) jm 0 (fun j m t ↦
      (S t * G ^ 1) * (1 : ℝ) ^ m * (rowG c j * Rr ^ j)))
    (hBim : NodeTimeRows (Icc a b) (fun t _ ↦ fBim t) jm 0 (fun j m t ↦
      (S t * G ^ 1) * (1 : ℝ) ^ m * (rowG c j * Rr ^ j)))
    (hCre : NodeTimeRows (Icc a b) (fun t _ ↦ fCre t) jm 0 (fun j m t ↦
      (S t * G ^ 1) * (1 : ℝ) ^ m * (rowG c j * Rr ^ j)))
    (hCim : NodeTimeRows (Icc a b) (fun t _ ↦ fCim t) jm 0 (fun j m t ↦
      (S t * G ^ 1) * (1 : ℝ) ^ m * (rowG c j * Rr ^ j)))
    (hDre : NodeTimeRows (Icc a b) (fun t _ ↦ fDre t) jm 0 (fun j m t ↦
      S' t * (1 : ℝ) ^ m * (rowG c j * Rr ^ j)))
    (hDim : NodeTimeRows (Icc a b) (fun t _ ↦ fDim t) jm 0 (fun j m t ↦
      S' t * (1 : ℝ) ^ m * (rowG c j * Rr ^ j)))
    (hηa : NodeTimeRows (Icc a b) (fun t _ ↦ ηa t) jm 0 (fun j m t ↦
      E t * (1 : ℝ) ^ m * (rowG c j * Rr ^ j)))
    (hηb : NodeTimeRows (Icc a b) (fun t _ ↦ ηb t) jm 0 (fun j m t ↦
      E t * (1 : ℝ) ^ m * (rowG c j * Rr ^ j))) :
    NodeTimeRows (Icc a b) (fun t _ ↦
      cϑ * (fAre t - ηb t * fBim t - ηa t * fCim t - ηa t * ηb t * fDre t) -
        sϑ * (fAim t + ηb t * fBre t + ηa t * fCre t - ηa t * ηb t * fDim t)) jm 0
      (fun j m t ↦ 2 * (S t * G ^ 2 + 6 * c ^ 6 * E t * S t * G +
        9 * c ^ 12 * E t ^ 2 * S' t) * 4 ^ m *
        (rowG c j * Rr ^ j)) := by
  have h0 : (0 : ℝ) ≤ 1 := zero_le_one
  have h01 : (0 : ℝ) ≤ 2 * 1 := by norm_num
  have hc6 : 0 ≤ 3 * c ^ 6 := by positivity
  have hSG1 : ∀ t, 0 ≤ S t * G ^ 1 := fun t ↦ mul_nonneg (hS t) (pow_nonneg hG 1)
  have hEE0 : ∀ t, 0 ≤ 3 * c ^ 6 * (E t * E t) := fun t ↦ mul_nonneg hc6 (mul_nonneg (hE t) (hE t))
  have hP1 := nodeRows_shp_mul hab hc hE hSG1 h0 le_rfl h0 le_rfl hRr le_rfl hRr le_rfl hηb hBim
  have hP2 := nodeRows_shp_mul hab hc hE hSG1 h0 le_rfl h0 le_rfl hRr le_rfl hRr le_rfl hηa hCim
  have hP3 := nodeRows_shp_mul hab hc hE hSG1 h0 le_rfl h0 le_rfl hRr le_rfl hRr le_rfl hηb hBre
  have hP4 := nodeRows_shp_mul hab hc hE hSG1 h0 le_rfl h0 le_rfl hRr le_rfl hRr le_rfl hηa hCre
  have hEE := nodeRows_shp_mul hab hc hE hE h0 le_rfl h0 le_rfl hRr le_rfl hRr le_rfl hηa hηb
  have hP5 := nodeRows_shp_mul hab hc hEE0 hS' h01 (le_refl (2 * 1 : ℝ)) h0
      (by norm_num : (1 : ℝ) ≤ 2 * 1)
    hRr le_rfl hRr le_rfl hEE hDre
  have hP6 := nodeRows_shp_mul hab hc hEE0 hS' h01 (le_refl (2 * 1 : ℝ)) h0
      (by norm_num : (1 : ℝ) ≤ 2 * 1)
    hRr le_rfl hRr le_rfl hEE hDim
  have hB1 :=
    nodeRows_add hab (nodeRows_add hab (nodeRows_add hab hAre (nodeRows_sum_aux_neg hab hP1))
    (nodeRows_sum_aux_neg hab hP2)) (nodeRows_sum_aux_neg hab hP5)
  have hB2 := nodeRows_add hab (nodeRows_add hab (nodeRows_add hab hAim hP3) hP4)
      (nodeRows_sum_aux_neg hab hP6)
  have hT := nodeRows_add hab (nodeRows_const_mul hab hB1 cϑ)
      (nodeRows_sum_aux_neg hab (nodeRows_const_mul hab hB2 sϑ))
  have hT' := nodeRows_sum_aux_congr hT (g := fun t _ ↦
      cϑ * (fAre t - ηb t * fBim t - ηa t * fCim t - ηa t * ηb t * fDre t) -
        sϑ * (fAim t + ηb t * fBre t + ηa t * fCre t - ηa t * ηb t * fDim t)) (fun t _ ↦ by ring)
  refine nodeRows_mono hT' le_rfl le_rfl fun j _ m hm t _ ↦ ?_
  have hm0 : m = 0 := Nat.le_zero.mp hm
  subst hm0
  have hρ : 0 ≤ rowG c j * Rr ^ j := by unfold rowG; positivity
  have hX0 : 0 ≤ (S t * G ^ 2 + 6 * c ^ 6 * E t * S t * G + 9 * c ^ 12 * E t ^ 2 * S' t) *
      (rowG c j * Rr ^ j) := by
    have := hS t; have := hS' t; have := hE t; positivity
  have key : ∀ u : ℝ, |u| ≤ 1 →
      |u| * (S t * G ^ 2 * (1 : ℝ) ^ 0 * (rowG c j * Rr ^ j) +
        3 * c ^ 6 * (E t * (S t * G ^ 1)) * (2 * 1 : ℝ) ^ 0 * (rowG c j * Rr ^ j) +
        3 * c ^ 6 * (E t * (S t * G ^ 1)) * (2 * 1 : ℝ) ^ 0 * (rowG c j * Rr ^ j) +
        3 * c ^ 6 * (3 * c ^ 6 * (E t * E t) * S' t) * (2 * (2 * 1) : ℝ) ^ 0 *
          (rowG c j * Rr ^ j)) ≤
      (S t * G ^ 2 + 6 * c ^ 6 * E t * S t * G + 9 * c ^ 12 * E t ^ 2 * S' t) *
          (rowG c j * Rr ^ j) := by
    intro u hu
    have heq : S t * G ^ 2 * (1 : ℝ) ^ 0 * (rowG c j * Rr ^ j) +
        3 * c ^ 6 * (E t * (S t * G ^ 1)) * (2 * 1 : ℝ) ^ 0 * (rowG c j * Rr ^ j) +
        3 * c ^ 6 * (E t * (S t * G ^ 1)) * (2 * 1 : ℝ) ^ 0 * (rowG c j * Rr ^ j) +
        3 * c ^ 6 * (3 * c ^ 6 * (E t * E t) * S' t) * (2 * (2 * 1) : ℝ) ^ 0 * (rowG c j * Rr ^ j) =
        (S t * G ^ 2 + 6 * c ^ 6 * E t * S t * G + 9 * c ^ 12 * E t ^ 2 * S' t) *
          (rowG c j * Rr ^ j) := by ring
    rw [heq]
    calc |u| * _ ≤ 1 * _ := mul_le_mul_of_nonneg_right hu hX0
      _ = _ := one_mul _
  have k1 := key cϑ hcϑ
  have k2 := key sϑ hsϑ
  simp only [pow_zero, pow_one, mul_one] at k1 k2 ⊢
  linarith

/-- Time rows of the node part of the shear. Above a threshold, after the ramp
(`t₁ ≥ tIn + 1/Nprev`), with background time data of order `i` with rate `L`, time rows `bbar L ^ a`
of the amplitude generator and `2K + 2 ≤ 2M + 3`, the following holds for piece `n` with
`1 ≤ n ≤ M`, harmonic `l ≥ 1` and slot `q`.

The velocity gradient at the origin of the local velocity `uK` of its vorticity packet minus the
plane wave shear `g(0) cos(ϑ_q) shear(ξ)` is smooth on `[t₁, τ]`, and its `j'`-th time derivative
for `j' ≤ i + 1` is at most `Cn j' (L + bbar σ) ^ j' N ^ (-(4β + β/2)) ν envScale n t`. -/
theorem shearDecomp_node_rows (Pr : Profiles) (β Cg : ℝ) (K : ℕ) :
    ∃ Cn : ℕ → ℝ, (∀ n, 0 ≤ Cn n) ∧ ∃ Nthr : ℝ, ∀ (p : LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : Background} (R : RecipeKin κ p.M B) (K' : S4Const) (Nprev : ℝ),
      GaugeHyp κ p B K' Nprev Cg → S4Hyp R p K' → AmpBound p R →
      ∀ (i : ℕ) (L : ℝ), BgTimeData κ p B K' i L →
      ∀ (t₁ bbar : ℝ), B.tIn + Nprev⁻¹ ≤ t₁ → t₁ < B.τ →
      (∀ a ≤ i, ∀ s ∈ Icc t₁ B.τ,
        ‖iteratedDerivWithin a (fun s ↦ ampGen (aCoef B R.Xt s) (bCoef R.Xt s)) (Icc t₁ B.τ) s‖ ≤
          bbar * L ^ a) →
      2 * K + 2 ≤ 2 * p.M + 3 →
      ∀ (n : ℕ), 1 ≤ n → n ≤ p.M → ∀ (l : ℕ), 1 ≤ l → ∀ (q : Fin 2),
        ContDiffOn ℝ ∞ (fun s ↦
          fderiv ℝ (uK p.N (phiL l (R.X s)) (Analysis.slotPhase q)
            ((piece Pr p R Nprev n).om.g l q s) K) 0 -
            ((piece Pr p R Nprev n).om.g l q s 0 * Real.cos (Analysis.slotPhase q)) •
              shearCLM (R.xi p.N s)) (Icc t₁ B.τ) ∧
        ∀ j' ≤ i + 1, ∀ t ∈ Icc t₁ B.τ,
          ‖iteratedDerivWithin j' (fun s ↦
              fderiv ℝ (uK p.N (phiL l (R.X s)) (Analysis.slotPhase q)
                ((piece Pr p R Nprev n).om.g l q s) K) 0 -
                ((piece Pr p R Nprev n).om.g l q s 0 * Real.cos (Analysis.slotPhase q)) •
                  shearCLM (R.xi p.N s)) (Icc t₁ B.τ) t‖ ≤
            Cn j' * (L + bbar * B.sigma κ) ^ j' * p.N ^ (-(4 * p.β + p.β / 2)) *
              (B.nu κ p.N * envScale p R n t) := by
  by_cases hβ : 0 < β ∧ β ≤ 1 / 80
  swap
  · refine ⟨fun _ ↦ 0, fun _ ↦ le_rfl, 0, ?_⟩
    intro p hpβ; intros
    exact absurd (And.intro (hpβ ▸ p.β_pos) (hpβ ▸ p.β_le)) hβ
  obtain ⟨hβ0, hβ1⟩ := hβ
  obtain ⟨c, hc2, N₁, hAK⟩ := shearDecomp_node_rows_aux_AK Pr β Cg K
  obtain ⟨N₂, hent⟩ := shearDecomp_node_rows_aux_entry Pr β Cg K
  obtain ⟨N₃, hN₃⟩ := exists_log_rpow_le_rpow (3 * c + 6 * Cg)
      (b := 1 - 17 / 2 * β) (by linarith)
  obtain ⟨N₄, hN₄⟩ := exists_log_rpow_le_rpow (2 * c + 6 * Cg + 1)
      (b := 1 - 4 * β) (by linarith)
  set D₀ : ℝ := 4 * 16 ^ K * (432 * c ^ 19 * 4 ^ (2 * K + 3)) ^ 2 with hD₀
  set Cst : ℝ := 2 * (((K : ℝ) + 1) * 2 ^ K) * (1641 * c ^ 30) * (2 * c) * D₀ with hCst
  refine ⟨fun j ↦ 4 * (Cst * rowG c j * (36 * c ^ 13) ^ j), fun j ↦ by
    have : 0 ≤ rowG c j := by { unfold rowG; positivity }; positivity,
    max (max N₁ N₂) (max (max N₃ N₄) (Real.exp (120 * c ^ 12 * D₀))), ?_⟩
  intro p hpβ hN κ B R K' Nprev hG hS hA i L hbg t₁ bbar ht₁ ht₁τ hamp hK n hn hnM l hl q
  have hN1 : N₁ ≤ p.N := le_trans (by simp only [le_max_iff, le_refl, true_or]) hN
  have hN2 : N₂ ≤ p.N := le_trans (by simp only [le_max_iff, le_refl, true_or, or_true]) hN
  have hN3 : N₃ ≤ p.N := le_trans (by simp only [le_max_iff, le_refl, true_or, or_true]) hN
  have hN4 : N₄ ≤ p.N := le_trans (by simp only [le_max_iff, le_refl, true_or, or_true]) hN
  have hN5 : Real.exp (120 * c ^ 12 * D₀) ≤ p.N :=
    le_trans (by simp only [le_max_iff, le_refl, or_true]) hN
  obtain ⟨hNpos, hlog, _, _⟩ := gauge_basic_bounds p hG
  have hab : t₁ < B.τ := ht₁τ
  have htIn : B.tIn ≤ t₁ :=
    le_trans (le_add_of_nonneg_right (inv_nonneg.2 (by linarith [hG.Nprev.1]))) ht₁
  have hJsub : Icc t₁ B.τ ⊆ Icc B.tIn B.τ := Icc_subset_Icc htIn le_rfl
  obtain ⟨G, Rr, S, S', E, hG1, hRr0, hRr, hS0, hS'0, hE0', hE1, hAKs, hGle, hE2, _, hSle, hS'le,
      hetaR, hjet, hDre, hDim⟩ :=
    hAK p hpβ hN1 R K' Nprev hG hS hA i L hbg t₁ bbar ht₁ ht₁τ hamp hK n hn hnM l hl q
  have hG0 : 0 ≤ G := by linarith
  have hγℓ : 0 < 2 * (p.gammaStar * p.ell) := by
    have hγ1 : 1 ≤ p.gammaStar := by
      unfold LayerParams.gammaStar
      have h1 := hG.psi0_pos; have h2 := hG.psi0_le
      rw [le_div_iff₀ h1]; linarith
    have hℓpos : 0 < p.ell := p.ell_pos
    positivity
  have hjid : ∀ t ∈ Icc t₁ B.τ, ∀ a b : Fin 2,
      (pdC a (pdC b (parAK p.N (phiL l (R.X t)) ((piece Pr p R Nprev n).om.g l q t) K)) 0).re =
        iteratedPartialDeriv [a, b] (fun x ↦
          (parAK p.N (phiL l (R.X t)) ((piece Pr p R Nprev n).om.g l q t) K x).re) 0 ∧
      (pdC a (pdC b (parAK p.N (phiL l (R.X t)) ((piece Pr p R Nprev n).om.g l q t) K)) 0).im =
        iteratedPartialDeriv [a, b] (fun x ↦
          (parAK p.N (phiL l (R.X t)) ((piece Pr p R Nprev n).om.g l q t) K x).im) 0 ∧
      (pdC a (parAK p.N (phiL l (R.X t)) ((piece Pr p R Nprev n).om.g l q t) K) 0).re =
        iteratedPartialDeriv [a] (fun x ↦
          (parAK p.N (phiL l (R.X t)) ((piece Pr p R Nprev n).om.g l q t) K x).re) 0 ∧
      (pdC a (parAK p.N (phiL l (R.X t)) ((piece Pr p R Nprev n).om.g l q t) K) 0).im =
        iteratedPartialDeriv [a] (fun x ↦
          (parAK p.N (phiL l (R.X t)) ((piece Pr p R Nprev n).om.g l q t) K x).im) 0 :=
    fun t ht a b ↦ shearDecomp_node_rows_aux_pdC Metric.isOpen_ball (Metric.mem_ball_self hγℓ)
      (hAKs t ht) a b
  set Q : ℝ → ℝ := fun t ↦ S t * G ^ 2 + 6 * c ^ 6 * E t * S t * G + 9 * c ^ 12 * E t ^ 2 *
      S' t with hQdef
  set H : Fin 2 → Fin 2 → ℝ → ℝ := fun a b s ↦
    (Real.cos (Analysis.slotPhase q) *
                ((pdC a
                  (pdC b (parAK p.N (phiL l (R.X s)) ((piece Pr p R Nprev n).om.g l q s) K)) 0).re -
                  ((((l : ℕ) : ℝ) • R.xi p.N s) b) *
                    (pdC a (parAK p.N (phiL l (R.X s))
                      ((piece Pr p R Nprev n).om.g l q s) K) 0).im -
                  ((((l : ℕ) : ℝ) • R.xi p.N s) a) *
                    (pdC b (parAK p.N (phiL l (R.X s))
                      ((piece Pr p R Nprev n).om.g l q s) K) 0).im -
                  ((((l : ℕ) : ℝ) • R.xi p.N s) a) * ((((l : ℕ) : ℝ) • R.xi p.N s) b) *
                    (parAK p.N (phiL l (R.X s)) ((piece Pr p R Nprev n).om.g l q s) K 0 -
                      parA p.N (phiL l (R.X s)) ((piece Pr p R Nprev n).om.g l q s) 0 0).re) -
              Real.sin (Analysis.slotPhase q) *
                ((pdC a
                  (pdC b (parAK p.N (phiL l (R.X s)) ((piece Pr p R Nprev n).om.g l q s) K)) 0).im +
                  ((((l : ℕ) : ℝ) • R.xi p.N s) b) *
                    (pdC a (parAK p.N (phiL l (R.X s))
                      ((piece Pr p R Nprev n).om.g l q s) K) 0).re +
                  ((((l : ℕ) : ℝ) • R.xi p.N s) a) *
                    (pdC b (parAK p.N (phiL l (R.X s))
                      ((piece Pr p R Nprev n).om.g l q s) K) 0).re -
                  ((((l : ℕ) : ℝ) • R.xi p.N s) a) * ((((l : ℕ) : ℝ) • R.xi p.N s) b) *
                    (parAK p.N (phiL l (R.X s)) ((piece Pr p R Nprev n).om.g l q s) K 0 -
                      parA p.N (phiL l (R.X s)) ((piece Pr p R Nprev n).om.g l q s) 0
                        0).im)) with hHdef
  have hF : ∀ s ∈ Icc t₁ B.τ, ∀ b : Fin 2,
      (fderiv ℝ (uK p.N (phiL l (R.X s)) (Analysis.slotPhase q)
        ((piece Pr p R Nprev n).om.g l q s) K) 0 -
          ((piece Pr p R Nprev n).om.g l q s 0 * Real.cos (Analysis.slotPhase q)) •
            shearCLM (R.xi p.N s)) (e b) =
        perp (∑ a : Fin 2, H a b s • e a) :=
    fun s hs b ↦ hent p hpβ hN2 R K' Nprev hG hS s (hJsub hs) n hn l hl q b
  have hH : ∀ a b : Fin 2, NodeTimeRows (Icc t₁ B.τ) (fun t _ ↦ H a b t) (i + 1) 0
      (fun j m t ↦ 2 * Q t * 4 ^ m * (rowG c j * Rr ^ j)) := by
    intro a b
    have jA := hjet [a, b] (by simp)
    have jBa := hjet [a] (by simp)
    have jBb := hjet [b] (by simp)
    have resh2 : ∀ {f : ℝ → R2 → ℝ}, NodeTimeRows (Icc t₁ B.τ) f (i + 1) 0
        (fun j m t ↦ (S t * G ^ [a, b].length) * (1 : ℝ) ^ m * (rowG c j * Rr ^ j)) →
        NodeTimeRows (Icc t₁ B.τ) f (i + 1) 0 (fun j m t ↦
          (S t * G ^ 2) * (1 : ℝ) ^ m * (rowG c j * Rr ^ j)) :=
      fun h ↦ nodeRows_mono h le_rfl le_rfl fun j _ m _ t _ ↦ le_of_eq (by simp)
    have resh1 : ∀ {f : ℝ → R2 → ℝ} {d : Fin 2}, NodeTimeRows (Icc t₁ B.τ) f (i + 1) 0
        (fun j m t ↦ (S t * G ^ [d].length) * (1 : ℝ) ^ m * (rowG c j * Rr ^ j)) →
        NodeTimeRows (Icc t₁ B.τ) f (i + 1) 0 (fun j m t ↦
          (S t * G ^ 1) * (1 : ℝ) ^ m * (rowG c j * Rr ^ j)) :=
      fun h ↦ nodeRows_mono h le_rfl le_rfl fun j _ m _ t _ ↦ le_of_eq (by simp)
    have h := shearDecomp_node_rows_aux_H hab hc2 (jm := i + 1) hG0 hRr0
        (Real.abs_cos_le_one (Analysis.slotPhase q))
      (Real.abs_sin_le_one (Analysis.slotPhase q)) S S' E _ _ _ _ _ _ _ _ _ _ hS0 hS'0 hE0'
      (resh2 jA.1) (resh2 jA.2) (resh1 jBa.1) (resh1 jBa.2) (resh1 jBb.1) (resh1 jBb.2) hDre hDim
        (hetaR a) (hetaR b)
    refine shearDecomp_node_rows_aux_congr (nodeRows_mono h le_rfl le_rfl fun j _ m _ t _ ↦
        le_of_eq (by simp only [hQdef])) ?_
    intro t ht _
    obtain ⟨e1, e2, e3, e4⟩ := hjid t ht a b
    obtain ⟨-, -, e5, e6⟩ := hjid t ht b a
    simp only [hHdef, e1, e2, e3, e4, e5, e6]
  have hH2 : ∀ a b : Fin 2, ContDiffOn ℝ ∞ (H a b) (Icc t₁ B.τ) ∧ ∀ j ≤ i + 1, ∀ t ∈ Icc t₁ B.τ,
      |iteratedDerivWithin j (H a b) (Icc t₁ B.τ) t| ≤ 2 * Q t * (rowG c j * Rr ^ j) := by
    intro a b
    refine ⟨by simpa [iteratedPartialDeriv_word] using nodeRows_smooth hab (hH a b) [],
        fun j hj t ht ↦ ?_⟩
    have h := (hH a b).2 [] (by simp) j hj t ht
    simpa [iteratedPartialDeriv_word] using h
  have hν0 : 0 ≤ B.nu κ p.N := by change 0 ≤ p.N * Real.sqrt (κ / B.Aflat); positivity
  have hth : 0 < p.thetaSeed := p.thetaSeed_pos
  have henv : ∀ t ∈ Icc t₁ B.τ, 0 ≤ envScale p R n t := fun t ht ↦ by
    unfold envScale
    exact mul_nonneg (mul_nonneg (hA t (hJsub ht)).1 hth.le) (Real.rpow_nonneg hNpos.le _)
  have hN1' : 1 ≤ p.N := by linarith [hG.N_ge, Real.add_one_le_exp (1 : ℝ)]
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast hl
  have hlogCst : 120 * c ^ 12 * D₀ ≤ Real.log p.N := by
    have := Real.log_le_log (Real.exp_pos _) hN5
    rwa [Real.log_exp] at this
  have hM : ∀ j, ∀ t ∈ Icc t₁ B.τ, 2 * Q t * (rowG c j * Rr ^ j) ≤
      (Cst * rowG c j * (36 * c ^ 13) ^ j) * (L + bbar * B.sigma κ) ^ j * p.N ^
        (-(4 * p.β + p.β / 2)) *
        (B.nu κ p.N * envScale p R n t) := by
    intro j t ht
    have hS1 := hSle t ht; have hS'1 := hS'le t ht
    rw [abs_mul] at hS1 hS'1
    have hνl : |B.nu κ p.N| * |(l : ℝ)| = |B.nu κ p.N * l| := (abs_mul _ _).symm
    rw [hνl] at hS1 hS'1
    have habs := shearDecomp_node_rows_aux_absorb c Cg p.β p.N (Real.log p.N) (p.gauge Cg)
        (lamPow p 1) (B.nu κ p.N)
      (envScale p R n t) (L + bbar * B.sigma κ) G (E t) (S t) (S' t) l Rr K j hc2 hN1' hlog rfl
      (by unfold lamPow; push_cast; ring_nf) hν0 (henv t ht) hG1 (hE1 t ht) hl1
        (hE2 t ht) hRr0 hRr hGle
      hS1 hS'1 (by rw [hpβ]; exact hN₃ p.N hN3) (by rw [hpβ]; exact hN₄ p.N hN4)
        (by rw [← hD₀]; exact hlogCst)
    change 2 * (S t * G ^ 2 + 6 * c ^ 6 * E t * S t * G + 9 * c ^ 12 * E t ^ 2 * S' t) *
        (rowG c j * Rr ^ j) ≤ _
    refine habs.trans (le_of_eq ?_)
    rw [hCst, hD₀]
  have hclm := shearDecomp_node_rows_aux_clm hab
    (fun s ↦
      fderiv ℝ (uK p.N (phiL l (R.X s)) (Analysis.slotPhase q)
        ((piece Pr p R Nprev n).om.g l q s) K) 0 -
      ((piece Pr p R Nprev n).om.g l q s 0 * Real.cos (Analysis.slotPhase q)) •
        shearCLM (R.xi p.N s))
    H hF (fun a b ↦ (hH2 a b).1) (i + 1)
    (fun j t ↦ (Cst * rowG c j * (36 * c ^ 13) ^ j) * (L + bbar * B.sigma κ) ^ j * p.N ^
      (-(4 * p.β + p.β / 2)) *
      (B.nu κ p.N * envScale p R n t))
    (fun a b j hj t ht ↦ ((hH2 a b).2 j hj t ht).trans (hM j t ht))
  refine ⟨hclm.1, fun j' hj' t ht ↦ (hclm.2 j' hj' t ht).trans (le_of_eq ?_)⟩
  ring

end Layer
end BoussinesqBlowup
