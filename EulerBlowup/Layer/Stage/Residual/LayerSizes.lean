/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Analysis.DiffToolkit
import EulerBlowup.Layer.Products
import EulerBlowup.Layer.Recipe.Tables

public import EulerBlowup.Layer.Stage.Layer
import CAS.CEGA
import Mathlib.Data.Nat.Choose.Multinomial

/-!
# Proposition 4.9 (iii), the sizes of a layer

The `C^k` norms of the swirl and the vorticity of a layer are at most a polylog times
`thetaPark * N ^ k` (Proposition 4.9 (iii), `cnorm_gamLayer_le`, `cnorm_omegaLayerR_le`). The proof
bounds the realized pieces: the swirl of piece `j` has `C^k` norm at most
`C (log N) ^ C N ^ (-1 + β) N ^ k N ^ (-β (j - 1))` (`prop49_iii_gam_size_aux`), and the vorticity
of piece `j ≤ M + 1` at most `C (log N) ^ C N ^ (β + k) N ^ (-β (j - 1))`
(`prop49_iii_om_size_aux`).
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff ENNReal NNReal

namespace EulerBlowup.Ring.Layer
open BoussinesqBlowup PDE

variable {κ : ℝ} {M : ℕ} {g : RingGeom} {B : NodeBackground g}

/-- Arithmetic for the `C^k` size of a realized piece: one product term is at most
`Cs G Sc 2 ^ (j k) N ^ k`. -/
private theorem prop49_node_grad_ring_s_cyl_3_aux_arith (N b : ℝ) (k i j l : ℕ) (cni E Cs G Sc : ℝ)
    (hN : 1 ≤ N) (hb1 : b ≤ 1 / 2) (hik : i ≤ k) (hl : l ≤ 2 ^ j)
    (hE0 : 0 ≤ E) (hE : E ≤ Sc)
    (hCs : 0 ≤ Cs) (hG : 0 ≤ G) (hcn : cni ≤ Cs * G * E * N ^ (2 * b * i)) :
    cni * (N * l) ^ (k - i) ≤
      Cs * G * Sc * (2 ^ (j * k) * N ^ (k : ℝ)) := by
  refine Layer.cn_mul_pow_le_of_cn_le N b k i j l cni (Cs * G * Sc) hN hb1 hik hl
    (mul_nonneg (mul_nonneg hCs hG) (hE0.trans hE)) (hcn.trans ?_)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hE (mul_nonneg hCs hG))
      (Real.rpow_nonneg (by linarith) _)

/-- The realized swirl of piece `j ≤ M + 1` has `C^k` norm at most `C (log N) ^ C envScale j N ^ k`.
-/
theorem prop49_node_grad_ring_s_cyl_3_aux_sizeT (g : RingGeom)
    (Pr : Layer.Profiles) (β Cg : ℝ)
    (hCg : 0 ≤ Cg) :
    ∃ Nthr : ℝ, ∀ (k j : ℕ), 1 ≤ j → ∃ C : ℝ, ∀ (p : Layer.LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K Nprev Cg → AmpBound p R → j ≤ p.M + 1 →
      ∀ t ∈ Icc B.tIn B.τ,
        Analysis.cnorm k (Layer.Pres2.realTh R.X p.N (piece Pr p R Nprev j) t) ≤
          ENNReal.ofReal (C * Real.log p.N ^ C * envScale p R j t * p.N ^ (k : ℝ)) := by
  obtain ⟨N₁, h47⟩ := envBound_recipe_ring g Pr β Cg hCg
  have hsm := piece_smooth_ring Pr β Cg
  refine ⟨N₁, ?_⟩
  intro k j hj
  obtain ⟨C45, hC45, e45, h45⟩ := exists_cnorm_mul_sin_cos_phase_le_ring g k
  have h47k : ∀ i : ℕ, ∃ C : ℝ, ∀ (p : Layer.LayerParams), p.β = β → N₁ ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K Nprev Cg → AmpBound p R → j ≤ p.M + 1 →
      ∀ t ∈ Icc B.tIn B.τ, EnvBoundAt (pieces Pr p R Nprev) p κ B R C j i t := fun i ↦ h47 i j hj
  choose Cenv hCenv using h47k
  set Cs : ℝ := 1 + ∑ i ∈ Finset.range (k + 1), |Cenv i|
  have hCs1 : 1 ≤ Cs := by
    have : 0 ≤ ∑ i ∈ Finset.range (k + 1), |Cenv i| := Finset.sum_nonneg fun i _ ↦ abs_nonneg _
    linarith
  have hCs0 : 0 ≤ Cs := by linarith
  have hCi : ∀ i ≤ k, |Cenv i| ≤ Cs := by
    intro i hi
    have : |Cenv i| ≤ ∑ i ∈ Finset.range (k + 1), |Cenv i| :=
      Finset.single_le_sum (fun i _ ↦ abs_nonneg (Cenv i)) (Finset.mem_range.mpr (by omega))
    linarith
  set A : ℝ := ((2 : ℝ) ^ j + 1) * 2 * (C45 * 2 ^ e45 * (((k : ℝ) + 1) * (Cs * 2 ^ (j * k))))
    with hAdef
  have hA0 : 0 ≤ A := by positivity
  set Cfin : ℝ := max A (Cs + Cg * e45) with hCfin
  refine ⟨Cfin, ?_⟩
  intro p hp hN κ B R K Nprev hH hA hjM t ht
  have hG := hH.gauge
  have hN₁ : N₁ ≤ p.N := hN
  have hPH := hH.phase t ht
  have hXs : ContDiff ℝ (⊤ : ℕ∞) (R.X t) := contDiff_of_phaseHypRing _ _ _ _ _ hPH.hx
  obtain ⟨hsuppAll, hseed⟩ := layer_tsupport_subset_seedSupp_ring Pr p R K Nprev Cg hH t ht
  obtain ⟨hLth, -, -, -, hz, -, -, -⟩ := piece_bands_ring Pr p R Nprev j hj
  have hNpos : 0 < p.N := p.N_pos
  have hN1 : 1 ≤ p.N := le_trans (by have := Real.add_one_le_exp (1 : ℝ); linarith) hG.N_ge
  have hlog1 : 1 ≤ Real.log p.N := hG.one_le_log_N
  have hlog0 : 0 ≤ Real.log p.N := by linarith
  have hβ2 : p.β ≤ 1 / 2 := by linarith [p.β_le]
  have hγ0 : 0 ≤ p.gammaStar := by linarith [hPH.one_le_γ]
  obtain ⟨hgr0, _⟩ := hA t ht
  have hE0 : 0 ≤ envScale p R j t := by
    unfold envScale
    have : 0 ≤ p.thetaSeed := p.thetaSeed_pos.le
    positivity
  have hE : envScale p R j t ≤ envScale p R j t := le_rfl
  set P := piece Pr p R Nprev j
  have hgs : ∀ (l : ℕ) (q : Fin 2), ContDiff ℝ ∞ (P.th.g l q t) := fun l q ↦
    (hsm p hp R K Nprev hH j hj t ht l q).1.1
  have hgsupp : ∀ (l : ℕ) (q : Fin 2),
      tsupport (P.th.g l q t) ⊆ Metric.ball (0 : R2) (p.gammaStar * p.ell) := fun l q ↦
    (hsuppAll j hj l q).1.trans hseed
  have hgenv : ∀ i ≤ k, ∀ (l : ℕ) (q : Fin 2),
      Analysis.cn i (P.th.g l q t) ≤
        Cs * Real.log p.N ^ Cs * envScale p R j t * p.N ^ (2 * p.β * i) := by
    intro i hi l q
    have h := (hCenv i p hp hN₁ R K Nprev hH hA hjM t ht l q).1
    have hrhs0 : 0 ≤ Cs * Real.log p.N ^ Cs * envScale p R j t * p.N ^ (2 * p.β * i) := by
      positivity
    have hCC : Cenv i * Real.log p.N ^ Cenv i ≤ Cs * Real.log p.N ^ Cs := by
      rcases le_or_gt (Cenv i) 0 with hc | _
      · exact le_trans (mul_nonpos_of_nonpos_of_nonneg hc (Real.rpow_nonneg hlog0 _))
          (by positivity)
      · have h1 : Cenv i ≤ Cs := le_trans (le_abs_self _) (hCi i hi)
        exact mul_le_mul h1 (Real.rpow_le_rpow_of_exponent_le hlog1 h1)
          (Real.rpow_nonneg hlog0 _) hCs0
    have hle : Cenv i * Real.log p.N ^ Cenv i * envScale p R j t * Layer.lamPow p i ≤
        Cs * Real.log p.N ^ Cs * envScale p R j t * p.N ^ (2 * p.β * i) := by
      unfold Layer.lamPow
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCC hE0)
        (Real.rpow_nonneg hNpos.le _)
    by_cases htop : Analysis.cnorm i (P.th.g l q t) = ⊤
    · have :
          ENNReal.ofReal (Cenv i * Real.log p.N ^ Cenv i *
            envScale p R j t * Layer.lamPow p i) = ⊤ :=
        eq_top_iff.mpr (htop ▸ h)
      exact absurd this ENNReal.ofReal_ne_top
    · unfold Analysis.cn
      exact ENNReal.toReal_le_of_le_ofReal hrhs0 (h.trans (ENNReal.ofReal_le_ofReal hle))
  set Sc : ℝ := envScale p R j t
  set T : ℝ := C45 * (2 ^ e45 * Real.log p.N ^ (Cg * e45)) *
      (((k : ℝ) + 1) * (Cs * Real.log p.N ^ Cs * Sc * (2 ^ (j * k) * p.N ^ (k : ℝ))))
  have hT0 : 0 ≤ T := by positivity
  have hstep3 : Analysis.cnorm k (Layer.Pres2.realTh R.X p.N P t) ≤
      ENNReal.ofReal (((P.th.L : ℝ) + 1) * (2 * T)) := by
    refine (Layer.cnorm_trig_modeSum_le_of_modes (fun l q ↦ P.th.g l q t) hT0 hXs
      (fun l hl ϑ g hg hs ↦ h45 (R.X t) p.M p.gammaStar K.CX _ hPH p.N hN1 l hl ϑ g hg hs) hgs
      (fun l _ q ↦ hgsupp l q) (fun q ↦ hz q t) fun l hl1 hlP q ↦ ?_).1
    have hlL : l ≤ 2 ^ j := by omega
    have hsum : ∑ i ∈ Finset.range (k + 1), Analysis.cn i (P.th.g l q t) * (p.N * l) ^ (k - i) ≤
        ((k : ℝ) + 1) * (Cs * Real.log p.N ^ Cs * Sc * (2 ^ (j * k) * p.N ^ (k : ℝ))) := by
      have heach : ∀ i ∈ Finset.range (k + 1),
          Analysis.cn i (P.th.g l q t) * (p.N * l) ^ (k - i) ≤
            Cs * Real.log p.N ^ Cs * Sc * (2 ^ (j * k) * p.N ^ (k : ℝ)) := by
        intro i hi
        have hik : i ≤ k := by have := Finset.mem_range.mp hi; omega
        exact prop49_node_grad_ring_s_cyl_3_aux_arith p.N p.β k i j l _ _ Cs
            (Real.log p.N ^ Cs) Sc hN1 hβ2 hik
          hlL hE0 hE hCs0 (Real.rpow_nonneg hlog0 _) (hgenv i hik l q)
      calc ∑ i ∈ Finset.range (k + 1), Analysis.cn i (P.th.g l q t) * (p.N * l) ^ (k - i)
          ≤ ∑ i ∈ Finset.range (k + 1),
              Cs * Real.log p.N ^ Cs * Sc * (2 ^ (j * k) * p.N ^ (k : ℝ)) :=
            Finset.sum_le_sum heach
        _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
    have hgauge := Layer.piece_size_th_aux_gauge (Real.log p.N) Cg p.gammaStar K.CX e45 hlog0 hγ0
      K.CX_pos.le hG.gammaStar hG.CX
    have hs0 : 0 ≤ ∑ i ∈ Finset.range (k + 1), Analysis.cn i (P.th.g l q t) * (p.N * l) ^ (k - i) :=
      Finset.sum_nonneg fun i _ ↦ mul_nonneg (Analysis.cn_nonneg _ _) (by positivity)
    calc C45 * (p.gammaStar + K.CX) ^ e45 *
          ∑ i ∈ Finset.range (k + 1), Analysis.cn i (P.th.g l q t) * (p.N * l) ^ (k - i)
        ≤ C45 * (2 ^ e45 * Real.log p.N ^ (Cg * e45)) *
            (((k : ℝ) + 1) * (Cs * Real.log p.N ^ Cs * Sc * (2 ^ (j * k) * p.N ^ (k : ℝ)))) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hgauge hC45) hsum hs0 (by positivity)
      _ = T := rfl
  refine hstep3.trans (ENNReal.ofReal_le_ofReal ?_)
  have hL : (P.th.L : ℝ) + 1 ≤ (2 : ℝ) ^ j + 1 := by
    have : (P.th.L : ℝ) ≤ (2 : ℝ) ^ j := by exact_mod_cast hLth
    linarith
  have hlogs : Real.log p.N ^ (Cg * e45) * Real.log p.N ^ Cs ≤ Real.log p.N ^ Cfin := by
    rw [← Real.rpow_add (by linarith)]
    exact Real.rpow_le_rpow_of_exponent_le hlog1
      (by rw [hCfin]; linarith [le_max_right A (Cs + Cg * e45)])
  have hAC : A ≤ Cfin := le_max_left _ _
  set Q : ℝ := Sc * p.N ^ (k : ℝ) with hQ
  have hQ0 : 0 ≤ Q := mul_nonneg hE0 (by positivity)
  have hTeq : T = (C45 * 2 ^ e45 * (((k : ℝ) + 1) * (Cs * 2 ^ (j * k)))) *
      (Real.log p.N ^ (Cg * e45) * Real.log p.N ^ Cs) * Q := by linarith
  calc ((P.th.L : ℝ) + 1) * (2 * T) ≤ ((2 : ℝ) ^ j + 1) * (2 * T) :=
        mul_le_mul_of_nonneg_right hL (by positivity)
    _ = A * ((Real.log p.N ^ (Cg * e45) * Real.log p.N ^ Cs) * Q) := by rw [hTeq, hAdef]; ring
    _ ≤ Cfin * (Real.log p.N ^ Cfin * Q) :=
        mul_le_mul hAC (mul_le_mul_of_nonneg_right hlogs hQ0) (by positivity) (le_trans hA0 hAC)
    _ = Cfin * Real.log p.N ^ Cfin * Sc * p.N ^ (k : ℝ) := by rw [hQ]; ring

/-- The realized swirl of piece `j` has `C^k` norm at most
`C (log N) ^ C N ^ (-1 + β) N ^ k N ^ (-β (j - 1))`. -/
private theorem prop49_iii_gam_size_aux (g : RingGeom) (Pr : Layer.Profiles) (β Cg : ℝ)
    (hCg : 0 ≤ Cg) :
    ∃ Nthr : ℝ, ∀ (k j : ℕ), 1 ≤ j → ∃ C : ℝ, ∀ (p : Layer.LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K Nprev Cg → AmpBound p R → j ≤ p.M + 1 →
      ∀ t ∈ Icc B.tIn B.τ,
        Analysis.cnorm k (Layer.Pres2.realTh R.X p.N (piece Pr p R Nprev j) t) ≤
          ENNReal.ofReal (C * Real.log p.N ^ C * p.N ^ (-1 + p.β) * p.N ^ (k : ℝ) *
            p.N ^ (-(p.β * ((j : ℝ) - 1)))) := by
  obtain ⟨N₁, hT⟩ := prop49_node_grad_ring_s_cyl_3_aux_sizeT g Pr β Cg hCg
  refine ⟨N₁, fun k j hj ↦ ?_⟩
  obtain ⟨C, hC⟩ := hT k j hj
  refine ⟨64 * max C 1, fun p hp hN κ B R K Nprev hH hA hjM t ht ↦ ?_⟩
  refine (hC p hp hN R K Nprev hH hA hjM t ht).trans (ENNReal.ofReal_le_ofReal ?_)
  have hNpos : 0 < p.N := p.N_pos
  have hlog1 : 1 ≤ Real.log p.N := hH.gauge.one_le_log_N
  have hlog0 : 0 ≤ Real.log p.N := by linarith
  obtain ⟨hgr0, hgr2⟩ := hA t ht
  have hgr : R.growth t * p.thetaSeed ≤ 64 * p.thetaPark := by
    exact hgr2.trans (by
      have hθ : (0 : ℝ) < p.thetaPark := p.thetaPark_pos
      nlinarith)
  have hE0 : 0 ≤ envScale p R j t := by
    unfold envScale
    have : 0 ≤ p.thetaSeed := p.thetaSeed_pos.le
    positivity
  have hE : envScale p R j t ≤ 64 * p.N ^ (-1 + p.β) * p.N ^ (-(p.β * ((j : ℝ) - 1))) := by
    unfold envScale
    have h := mul_le_mul_of_nonneg_right hgr
      (Real.rpow_nonneg hNpos.le (-(p.β * ((j : ℝ) - 1))))
    simpa [Layer.LayerParams.thetaPark] using h
  have hC1 : (1 : ℝ) ≤ max C 1 := le_max_right _ _
  have hCC : C * Real.log p.N ^ C ≤ max C 1 * Real.log p.N ^ (64 * max C 1) := by
    have hle : Real.log p.N ^ max C 1 ≤ Real.log p.N ^ (64 * max C 1) :=
      Real.rpow_le_rpow_of_exponent_le hlog1 (by linarith)
    rcases le_or_gt C 0 with hc | _
    · exact (mul_nonpos_of_nonpos_of_nonneg hc (Real.rpow_nonneg hlog0 _)).trans
        (mul_nonneg (by linarith) (Real.rpow_nonneg hlog0 _))
    · exact mul_le_mul (le_max_left _ _)
        ((Real.rpow_le_rpow_of_exponent_le hlog1 (le_max_left _ _)).trans hle)
        (Real.rpow_nonneg hlog0 _) (by linarith)
  calc C * Real.log p.N ^ C * envScale p R j t * p.N ^ (k : ℝ)
      ≤ max C 1 * Real.log p.N ^ (64 * max C 1) *
          (64 * p.N ^ (-1 + p.β) * p.N ^ (-(p.β * ((j : ℝ) - 1)))) * p.N ^ (k : ℝ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul hCC hE hE0
          (mul_nonneg (by linarith) (Real.rpow_nonneg hlog0 _))) (Real.rpow_nonneg hNpos.le _)
    _ = 64 * max C 1 * Real.log p.N ^ (64 * max C 1) * p.N ^ (-1 + p.β) * p.N ^ (k : ℝ) *
          p.N ^ (-(p.β * ((j : ℝ) - 1))) := by ring

/-- Proposition 4.9 (iii) for the ring swirl: past a threshold in `N`, the layer swirl has `C^k`
norm at most `C (log N) ^ C θ_park N ^ k` at every time of the stage. -/
theorem cnorm_gamLayer_le (g : RingGeom) (Pr : Layer.Profiles) (β Cg : ℝ) (hCg : 0 ≤ Cg) :
    ∃ Nthr : ℝ, ∀ k : ℕ, ∃ C : ℝ, ∀ (p : Layer.LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K Nprev Cg → AmpBound p R →
      ∀ t ∈ Icc B.tIn B.τ,
        Analysis.cnorm k (gamLayer Pr p R Nprev t) ≤
          ENNReal.ofReal (C * Real.log p.N ^ C * p.thetaPark * p.N ^ (k : ℝ)) := by
  classical
  obtain ⟨N0, h0⟩ := prop49_iii_gam_size_aux g Pr β Cg hCg
  have h1 := piece_smooth_ring Pr β Cg
  choose C hC using h0
  refine ⟨N0, fun k ↦ ?_⟩
  set Mβ : ℕ := Nat.ceil (1 / β ^ 2) with hMβ
  set Ct : ℝ := ∑ j ∈ Finset.range (Mβ + 1), (if h : 1 ≤ j then max (C k j h) 0 else 0) with hCt
  have hCt0 : 0 ≤ Ct := Finset.sum_nonneg fun j _ ↦ by split_ifs <;> simp
  have hCj : ∀ j (h : 1 ≤ j), j ∈ Finset.range (Mβ + 1) → max (C k j h) 0 ≤ Ct := by
    intro j h hj
    have := Finset.single_le_sum (f := fun j ↦ if h : 1 ≤ j then max (C k j h) 0 else 0)
      (fun j _ ↦ by split_ifs <;> simp) hj
    simpa [h] using this
  refine ⟨Ct, ?_⟩
  intro p hpβ hpN κ B R K Nprev hH hA t ht
  have hG := hH.gauge
  have hN0 : N0 ≤ p.N := hpN
  have hNpos : 0 < p.N := p.N_pos
  have hN1' : 1 ≤ p.N := (Real.one_lt_exp_iff.2 one_pos).le.trans hG.N_ge
  have hlog : 1 ≤ Real.log p.N := hG.one_le_log_N
  have hM : p.M = Mβ := by rw [hMβ, Layer.LayerParams.M, hpβ]
  have hsm := h1 p hpβ R K Nprev hH
  have hXs : ContDiff ℝ (⊤ : ℕ∞) (R.X t) :=
    contDiff_of_phaseHypRing _ _ _ _ _ (hH.phase t ht).hx
  set P : ℝ := p.N ^ (-1 + p.β) * p.N ^ (k : ℝ) with hPdef
  have hP : 0 ≤ P := mul_nonneg (Real.rpow_nonneg hNpos.le _) (Real.rpow_nonneg hNpos.le _)
  have hpiece : ∀ j ∈ Finset.range (p.M + 1),
      (ContDiff ℝ k (Layer.Pres2.realTh R.X p.N (piece Pr p R Nprev j) t) ∧
        HasCompactSupport (Layer.Pres2.realTh R.X p.N (piece Pr p R Nprev j) t)) ∧
      Analysis.cn k (Layer.Pres2.realTh R.X p.N (piece Pr p R Nprev j) t) ≤
        (if h : 1 ≤ j then max (C k j h) 0 else 0) * Real.log p.N ^ Ct * P := by
    intro j hj
    rcases Nat.eq_zero_or_pos j with hj0 | hpos
    · subst hj0
      have hz : Layer.Pres2.realTh R.X p.N (piece Pr p R Nprev 0) t = fun _ ↦ 0 := by
        funext x; simp [piece, pieceFam, Layer.Pres2.realTh, Layer.Pres2.zero, Analysis.Pres.zero]
      rw [hz]
      refine ⟨⟨contDiff_const, HasCompactSupport.zero⟩, ?_⟩
      have h := Analysis.cn_smul (j := k) (g := fun _ ↦ (0 : ℝ)) 0
      simp only [mul_zero, abs_zero, zero_mul] at h
      rw [dite_eq_right (by omega), zero_mul, zero_mul]
      exact h.le
    · have hsmooth : ContDiff ℝ ∞ (Layer.Pres2.realTh R.X p.N (piece Pr p R Nprev j) t) := by
        unfold Layer.Pres2.realTh
        refine ContDiff.sum fun l _ ↦ ContDiff.sum fun q _ ↦ ?_
        obtain ⟨⟨hs, -⟩, -⟩ := hsm j hpos t ht l q
        exact hs.mul (Real.contDiff_sin.comp ((contDiff_const.mul hXs).add contDiff_const))
      have hsupp : HasCompactSupport (Layer.Pres2.realTh R.X p.N (piece Pr p R Nprev j) t) := by
        obtain ⟨hsp, hball⟩ := layer_tsupport_subset_seedSupp_ring Pr p R K Nprev Cg hH t ht
        refine IsCompact.of_isClosed_subset (isCompact_closedBall (0 : R2) (p.gammaStar * p.ell))
          (isClosed_tsupport _) (closure_minimal (fun x hx ↦ by_contra fun h' ↦
            (Function.mem_support.mp hx) ?_) Metric.isClosed_closedBall)
        unfold Layer.Pres2.realTh
        refine Finset.sum_eq_zero fun l _ ↦ Finset.sum_eq_zero fun q _ ↦ ?_
        have hx' : x ∉ tsupport ((piece Pr p R Nprev j).th.g l q t) := fun h ↦
          h' (Metric.ball_subset_closedBall (hball ((hsp j hpos l q).1 h)))
        rw [image_eq_zero_of_notMem_tsupport hx', zero_mul]
      have hk : ContDiff ℝ k (Layer.Pres2.realTh R.X p.N (piece Pr p R Nprev j) t) :=
        hsmooth.of_le (by exact_mod_cast le_top)
      refine ⟨⟨hk, hsupp⟩, ?_⟩
      have hsize := hC k j hpos p hpβ hN0 R K Nprev hH hA
        (by have := Finset.mem_range.mp hj; omega) t ht
      have hcn := Layer.cn_le_max_of_cnorm_le hsize
      rw [dite_eq_left (show 1 ≤ j from hpos)]
      refine hcn.trans ?_
      have he0 : 0 < p.N ^ (-(p.β * ((j : ℝ) - 1))) := Real.rpow_pos_of_pos hNpos _
      have he : p.N ^ (-(p.β * ((j : ℝ) - 1))) ≤ 1 := by
        apply Real.rpow_le_one_of_one_le_of_nonpos hN1'
        have : (1 : ℝ) ≤ j := by exact_mod_cast hpos
        have := p.β_pos
        nlinarith
      have hmem : j ∈ Finset.range (Mβ + 1) := by rwa [← hM]
      have := Layer.max_mul_rpow_mul_le_of_le_one (hCj j hpos hmem) hlog hP he0 he (C := C k j hpos)
      calc max (C k j hpos * Real.log p.N ^ C k j hpos * p.N ^ (-1 + p.β) * p.N ^ (k : ℝ) *
              p.N ^ (-(p.β * ((j : ℝ) - 1)))) 0
          = max (C k j hpos * Real.log p.N ^ C k j hpos * P * p.N ^
            (-(p.β * ((j : ℝ) - 1)))) 0 := by
            rw [hPdef]; ring_nf
        _ ≤ max (C k j hpos) 0 * Real.log p.N ^ Ct * P := this
  have hmemb : ∀ j ∈ Finset.range p.M, j + 1 ∈ Finset.range (p.M + 1) := fun j hj ↦
    Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; omega)
  obtain ⟨hcd, hcs, hsum⟩ := Layer.cn_finset_sum_le (Finset.range p.M)
    (fun j ↦ Layer.Pres2.realTh R.X p.N (piece Pr p R Nprev (j + 1)) t) k
    (fun j hj ↦ (hpiece (j + 1) (hmemb j hj)).1)
  have hbound : Analysis.cn k (gamLayer Pr p R Nprev t) ≤ Ct * Real.log p.N ^ Ct * P := by
    refine hsum.trans ?_
    calc ∑ j ∈ Finset.range p.M,
          Analysis.cn k (Layer.Pres2.realTh R.X p.N (piece Pr p R Nprev (j + 1)) t)
        ≤ ∑ j ∈ Finset.range p.M,
            (if h : 1 ≤ j + 1 then max (C k (j + 1) h) 0 else 0) * Real.log p.N ^ Ct * P :=
          Finset.sum_le_sum fun j hj ↦ (hpiece (j + 1) (hmemb j hj)).2
      _ = Ct * Real.log p.N ^ Ct * P := by
          rw [← Finset.sum_mul, ← Finset.sum_mul, hCt, hM, Finset.sum_range_succ']
          simp
  have hrhs : 0 ≤ Ct * Real.log p.N ^ Ct * P :=
    mul_nonneg (mul_nonneg hCt0 (Real.rpow_nonneg (zero_le_one.trans hlog) _)) hP
  have hfin : Analysis.cnorm k (gamLayer Pr p R Nprev t) ≠ ⊤ := (Analysis.cnorm_lt_top hcd hcs).ne
  rw [show C = C from rfl] at hC
  have := (Analysis.cnorm_le_ofReal_iff hfin hrhs).2 hbound
  simpa [hPdef, Layer.LayerParams.thetaPark, mul_assoc] using this

/-- The realized vorticity of piece `j ≤ M + 1` has `C^k` norm at most
`C (log N) ^ C N ^ (β + k) N ^ (-β (j - 1))`. -/
private theorem prop49_iii_om_size_aux (g : RingGeom) (Pr : Layer.Profiles) (β Cg : ℝ)
    (hCg : 0 ≤ Cg) :
    ∃ Nthr : ℝ, ∀ (k j : ℕ), 1 ≤ j → ∃ C : ℝ, ∀ (p : Layer.LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K Nprev Cg → AmpBound p R → j ≤ p.M + 1 →
      ∀ t ∈ Icc B.tIn B.τ,
        Analysis.cnorm k (Layer.Pres2.realOm R.X p.N (piece Pr p R Nprev j) t) ≤
          ENNReal.ofReal (C * Real.log p.N ^ C * p.N ^ (p.β + k) * p.N ^
            (-(p.β * ((j : ℝ) - 1)))) := by
  obtain ⟨N₁, h47⟩ := envBound_recipe_ring g Pr β Cg hCg
  have hsm := piece_smooth_ring Pr β Cg
  refine ⟨N₁, ?_⟩
  intro k j hj
  obtain ⟨C45, hC45, e45, h45⟩ := exists_cnorm_mul_sin_cos_phase_le_ring g k
  have h47k : ∀ i : ℕ, ∃ C : ℝ, ∀ (p : Layer.LayerParams), p.β = β → N₁ ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K Nprev Cg → AmpBound p R → j ≤ p.M + 1 →
      ∀ t ∈ Icc B.tIn B.τ, EnvBoundAt (pieces Pr p R Nprev) p κ B R C j i t := fun i ↦ h47 i j hj
  choose Cenv hCenv using h47k
  set Cs : ℝ := 1 + ∑ i ∈ Finset.range (k + 1), |Cenv i|
  have hCs1 : 1 ≤ Cs := by
    have : 0 ≤ ∑ i ∈ Finset.range (k + 1), |Cenv i| := Finset.sum_nonneg fun i _ ↦ abs_nonneg _
    linarith
  have hCs0 : 0 ≤ Cs := by linarith
  have hCi : ∀ i ≤ k, |Cenv i| ≤ Cs := by
    intro i hi
    have : |Cenv i| ≤ ∑ i ∈ Finset.range (k + 1), |Cenv i| :=
      Finset.single_le_sum (fun i _ ↦ abs_nonneg (Cenv i)) (Finset.mem_range.mpr (by omega))
    linarith
  set A : ℝ := ((2 : ℝ) ^ j + 1) * 2 *
      (C45 * 2 ^ e45 * (((k : ℝ) + 1) * ((2 : ℝ) ^ j * Cs * 64 * 2 ^ (j * k)))) with hAdef
  have hA0 : 0 ≤ A := by positivity
  set Cfin : ℝ := max A (Cs + Cg * e45 + Cg) with hCfin
  refine ⟨Cfin, ?_⟩
  intro p hp hN κ B R K Nprev hH hA hjM t ht
  have hG := hH.gauge
  have hN₁ : N₁ ≤ p.N := hN
  have hPH := hH.phase t ht
  have hXs : ContDiff ℝ (⊤ : ℕ∞) (R.X t) := contDiff_of_phaseHypRing _ _ _ _ _ hPH.hx
  obtain ⟨hsuppAll, hseed⟩ := layer_tsupport_subset_seedSupp_ring Pr p R K Nprev Cg hH t ht
  obtain ⟨-, hLom, -, -, -, hz, -, -⟩ := piece_bands_ring Pr p R Nprev j hj
  obtain ⟨hnu0, hnu⟩ := Layer.piece_size_om_aux_nu p B.toBackground K Nprev Cg hG
  have hNpos : 0 < p.N := p.N_pos
  have hN1 : 1 ≤ p.N := le_trans (by have := Real.add_one_le_exp (1 : ℝ); linarith) hG.N_ge
  have hlog1 : 1 ≤ Real.log p.N := hG.one_le_log_N
  have hlog0 : 0 ≤ Real.log p.N := by linarith
  have hβ2 : p.β ≤ 1 / 2 := by linarith [p.β_le]
  have hγ0 : 0 ≤ p.gammaStar := by linarith [hPH.one_le_γ]
  have hgauge0 : 0 ≤ p.gauge Cg := by unfold Layer.LayerParams.gauge; exact Real.rpow_nonneg hlog0 _
  obtain ⟨hgr0, hgr2⟩ := hA t ht
  have hgr : R.growth t * p.thetaSeed ≤ 64 * p.thetaPark := by
    exact hgr2.trans (by
      have hθ : (0 : ℝ) < p.thetaPark := p.thetaPark_pos
      nlinarith)
  have hE0 : 0 ≤ envScale p R j t := by
    unfold envScale
    have : 0 ≤ p.thetaSeed := p.thetaSeed_pos.le
    positivity
  have hE : envScale p R j t ≤ 64 * p.N ^ (-1 + p.β) * p.N ^ (-(p.β * ((j : ℝ) - 1))) := by
    have h := mul_le_mul_of_nonneg_right hgr
      (Real.rpow_nonneg hNpos.le (-(p.β * ((j : ℝ) - 1))))
    simpa only [envScale, Layer.LayerParams.thetaPark] using h
  set P := piece Pr p R Nprev j
  have hgs : ∀ (l : ℕ) (q : Fin 2), ContDiff ℝ ∞ (P.om.g l q t) := fun l q ↦
    (hsm p hp R K Nprev hH j hj t ht l q).2.1.1
  have hgsupp : ∀ (l : ℕ) (q : Fin 2),
      tsupport (P.om.g l q t) ⊆ Metric.ball (0 : R2) (p.gammaStar * p.ell) := fun l q ↦
    (hsuppAll j hj l q).2.1.trans hseed
  have hgenv : ∀ i ≤ k, ∀ (l : ℕ) (q : Fin 2),
      Analysis.cn i (P.om.g l q t) ≤
        B.nu κ p.N * l * (Cs * Real.log p.N ^ Cs * envScale p R j t * p.N ^ (2 * p.β * i)) := by
    intro i hi l q
    have h := (hCenv i p hp hN₁ R K Nprev hH hA hjM t ht l q).2
    have hνl : 0 ≤ B.nu κ p.N * l := by positivity
    have hrhs0 : 0 ≤ B.nu κ p.N * l *
        (Cs * Real.log p.N ^ Cs * envScale p R j t * p.N ^ (2 * p.β * i)) := by positivity
    have hCC : Cenv i * Real.log p.N ^ Cenv i ≤ Cs * Real.log p.N ^ Cs := by
      rcases le_or_gt (Cenv i) 0 with hc | _
      · exact le_trans (mul_nonpos_of_nonpos_of_nonneg hc (Real.rpow_nonneg hlog0 _))
          (by positivity)
      · have h1 : Cenv i ≤ Cs := le_trans (le_abs_self _) (hCi i hi)
        exact mul_le_mul h1 (Real.rpow_le_rpow_of_exponent_le hlog1 h1)
          (Real.rpow_nonneg hlog0 _) hCs0
    have hle : B.nu κ p.N * l *
        (Cenv i * Real.log p.N ^ Cenv i * envScale p R j t * Layer.lamPow p i) ≤
        B.nu κ p.N * l * (Cs * Real.log p.N ^ Cs * envScale p R j t * p.N ^ (2 * p.β * i)) := by
      unfold Layer.lamPow
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hCC hE0) (Real.rpow_nonneg hNpos.le _)) hνl
    by_cases htop : Analysis.cnorm i (P.om.g l q t) = ⊤
    · have : ENNReal.ofReal (B.nu κ p.N * l *
          (Cenv i * Real.log p.N ^ Cenv i * envScale p R j t * Layer.lamPow p i)) = ⊤ :=
        eq_top_iff.mpr (htop ▸ h)
      exact absurd this ENNReal.ofReal_ne_top
    · unfold Analysis.cn
      exact ENNReal.toReal_le_of_le_ofReal hrhs0 (h.trans (ENNReal.ofReal_le_ofReal hle))
  set Sc : ℝ := 64 * p.N ^ (-1 + p.β) * p.N ^ (-(p.β * ((j : ℝ) - 1))) with hSc
  set T : ℝ := C45 * (2 ^ e45 * Real.log p.N ^ (Cg * e45)) *
      (((k : ℝ) + 1) * ((p.N * p.gauge Cg * (2 : ℝ) ^ j * Cs) * Real.log p.N ^ Cs * Sc *
        (2 ^ (j * k) * p.N ^ (k : ℝ)))) with hT
  have hT0 : 0 ≤ T := by positivity
  have hstep3 : Analysis.cnorm k (Layer.Pres2.realOm R.X p.N P t) ≤
      ENNReal.ofReal (((P.om.L : ℝ) + 1) * (2 * T)) := by
    refine (Layer.cnorm_trig_modeSum_le_of_modes (fun l q ↦ P.om.g l q t) hT0 hXs
      (fun l hl ϑ g hg hs ↦ h45 (R.X t) p.M p.gammaStar K.CX _ hPH p.N hN1 l hl ϑ g hg hs) hgs
      (fun l _ q ↦ hgsupp l q) (fun q ↦ hz q t) fun l hl1 hlP q ↦ ?_).2
    have hlL : l ≤ 2 ^ j := by omega
    have hlR : (l : ℝ) ≤ (2 : ℝ) ^ j := by exact_mod_cast hlL
    have hsum : ∑ i ∈ Finset.range (k + 1), Analysis.cn i (P.om.g l q t) * (p.N * l) ^ (k - i) ≤
        ((k : ℝ) + 1) * ((p.N * p.gauge Cg * (2 : ℝ) ^ j * Cs) * Real.log p.N ^ Cs * Sc *
          (2 ^ (j * k) * p.N ^ (k : ℝ))) := by
      have heach : ∀ i ∈ Finset.range (k + 1),
          Analysis.cn i (P.om.g l q t) * (p.N * l) ^ (k - i) ≤
            (p.N * p.gauge Cg * (2 : ℝ) ^ j * Cs) * Real.log p.N ^ Cs * Sc *
              (2 ^ (j * k) * p.N ^ (k : ℝ)) := by
        intro i hi
        have hik : i ≤ k := by have := Finset.mem_range.mp hi; omega
        have hcn : Analysis.cn i (P.om.g l q t) ≤
            (B.nu κ p.N * l * Cs) * Real.log p.N ^ Cs * envScale p R j t * p.N ^ (2 * p.β * i) :=
          le_of_le_of_eq (hgenv i hik l q) (by ring)
        have h1 := prop49_node_grad_ring_s_cyl_3_aux_arith p.N p.β k i j l _ _ (B.nu κ p.N * l * Cs)
          (Real.log p.N ^ Cs) _ hN1 hβ2 hik hlL hE0 hE (by positivity)
            (Real.rpow_nonneg hlog0 _) hcn
        refine h1.trans ?_
        have hνl : B.nu κ p.N * l * Cs ≤ p.N * p.gauge Cg * (2 : ℝ) ^ j * Cs :=
          mul_le_mul_of_nonneg_right (mul_le_mul hnu hlR (Nat.cast_nonneg l) (by positivity)) hCs0
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hνl (Real.rpow_nonneg hlog0 _)) (by positivity))
          (by positivity)
      calc ∑ i ∈ Finset.range (k + 1), Analysis.cn i (P.om.g l q t) * (p.N * l) ^ (k - i)
          ≤ ∑ i ∈ Finset.range (k + 1),
              (p.N * p.gauge Cg * (2 : ℝ) ^ j * Cs) * Real.log p.N ^ Cs * Sc *
                (2 ^ (j * k) * p.N ^ (k : ℝ)) := Finset.sum_le_sum heach
        _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
    have hgauge := Layer.piece_size_th_aux_gauge (Real.log p.N) Cg p.gammaStar K.CX e45 hlog0 hγ0
      K.CX_pos.le hG.gammaStar hG.CX
    have hs0 : 0 ≤ ∑ i ∈ Finset.range (k + 1), Analysis.cn i (P.om.g l q t) * (p.N * l) ^ (k - i) :=
      Finset.sum_nonneg fun i _ ↦ mul_nonneg (Analysis.cn_nonneg _ _) (by positivity)
    calc C45 * (p.gammaStar + K.CX) ^ e45 *
          ∑ i ∈ Finset.range (k + 1), Analysis.cn i (P.om.g l q t) * (p.N * l) ^ (k - i)
        ≤ C45 * (2 ^ e45 * Real.log p.N ^ (Cg * e45)) *
            (((k : ℝ) + 1) * ((p.N * p.gauge Cg * (2 : ℝ) ^ j * Cs) * Real.log p.N ^ Cs * Sc *
              (2 ^ (j * k) * p.N ^ (k : ℝ)))) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hgauge hC45) hsum hs0 (by positivity)
      _ = T := rfl
  refine hstep3.trans (ENNReal.ofReal_le_ofReal ?_)
  have hL : (P.om.L : ℝ) + 1 ≤ (2 : ℝ) ^ j + 1 := by
    have : (P.om.L : ℝ) ≤ (2 : ℝ) ^ j := by exact_mod_cast hLom
    linarith
  have hlogs : Real.log p.N ^ (Cg * e45) * Real.log p.N ^ Cs * p.gauge Cg ≤
      Real.log p.N ^ Cfin := by
    unfold Layer.LayerParams.gauge
    rw [← Real.rpow_add (by linarith), ← Real.rpow_add (by linarith)]
    exact Real.rpow_le_rpow_of_exponent_le hlog1
      (by rw [hCfin]; linarith [le_max_right A (Cs + Cg * e45 + Cg)])
  have hAC : A ≤ Cfin := le_max_left _ _
  have hNpow : p.N ^ (-1 + p.β) * p.N * p.N ^ (k : ℝ) = p.N ^ (p.β + k) := by
    conv_lhs => rw [show (p.N ^ (-1 + p.β) * p.N * p.N ^ (k : ℝ)) =
      p.N ^ (-1 + p.β) * p.N ^ (1 : ℝ) * p.N ^ (k : ℝ) by rw [Real.rpow_one]]
    rw [← Real.rpow_add hNpos, ← Real.rpow_add hNpos]; congr 1; ring
  set Q : ℝ := p.N ^ (p.β + k) * p.N ^ (-(p.β * ((j : ℝ) - 1))) with hQ
  have hQ0 : 0 ≤ Q := by positivity
  have hTeq : T = (C45 * 2 ^ e45 * (((k : ℝ) + 1) * ((2 : ℝ) ^ j * Cs * 64 * 2 ^ (j * k)))) *
      (Real.log p.N ^ (Cg * e45) * Real.log p.N ^ Cs * p.gauge Cg) * Q := by
    rw [hT, hSc, hQ, ← hNpow]; ring
  calc ((P.om.L : ℝ) + 1) * (2 * T) ≤ ((2 : ℝ) ^ j + 1) * (2 * T) :=
        mul_le_mul_of_nonneg_right hL (by positivity)
    _ = A * ((Real.log p.N ^ (Cg * e45) * Real.log p.N ^ Cs * p.gauge Cg) * Q) := by
        rw [hTeq, hAdef]; ring
    _ ≤ Cfin * (Real.log p.N ^ Cfin * Q) :=
        mul_le_mul hAC (mul_le_mul_of_nonneg_right hlogs hQ0) (by positivity) (le_trans hA0 hAC)
    _ = Cfin * Real.log p.N ^ Cfin * p.N ^ (p.β + k) *
          p.N ^ (-(p.β * ((j : ℝ) - 1))) := by rw [hQ]; ring

/-- Proposition 4.9 (iii) for the ring vorticity: past a threshold in `N`, the corrected layer
vorticity has `C^k` norm at most `C (log N) ^ C ν θ_park N ^ k` at every time of the stage. -/
theorem cnorm_omegaLayerR_le (g : RingGeom) (Pr : Layer.Profiles) (β Cg : ℝ)
    (hCg : 0 ≤ Cg) (χ₀ : R2 → ℝ)
    (hχ : IsCorrectorBumpN g χ₀) :
    ∃ Nthr : ℝ, ∀ k : ℕ, ∃ C : ℝ, ∀ (p : Layer.LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K Nprev Cg → AmpBound p R →
      ∀ t ∈ Icc B.tIn B.τ,
        Analysis.cnorm k (omegaLayerR Pr p R Nprev χ₀ t) ≤
          ENNReal.ofReal (C * Real.log p.N ^ C * B.nu κ p.N * p.thetaPark * p.N ^ (k : ℝ)) := by
  classical
  have hχc : HasCompactSupport χ₀ :=
    (isCompact_closedBall (0 : R2) (g.R₀ / 2)).of_isClosed_subset (isClosed_tsupport _)
      (hχ.supp.trans Metric.ball_subset_closedBall)
  obtain ⟨N0, h0⟩ := prop49_iii_om_size_aux g Pr β Cg hCg
  have h1 := piece_smooth_ring Pr β Cg
  obtain ⟨N2, h2⟩ := corrector_small_N g Pr β Cg hCg 0
  choose C hC using h0
  refine ⟨max N0 N2, fun k ↦ ?_⟩
  set Mβ : ℕ := Nat.ceil (1 / β ^ 2) with hMβ
  set Ct : ℝ := ∑ j ∈ Finset.range (Mβ + 1), (if h : 1 ≤ j then max (C k j h) 0 else 0) with hCt
  have hCt0 : 0 ≤ Ct := Finset.sum_nonneg fun j _ ↦ by split_ifs <;> simp
  have hCj : ∀ j (h : 1 ≤ j), j ∈ Finset.range (Mβ + 1) → max (C k j h) 0 ≤ Ct := by
    intro j h hj
    have := Finset.single_le_sum (f := fun j ↦ if h : 1 ≤ j then max (C k j h) 0 else 0)
      (fun j _ ↦ by split_ifs <;> simp) hj
    simpa [h] using this
  set cχ : ℝ := Analysis.cn k χ₀
  refine ⟨Ct + |Cg| + 64 * cχ + 1, ?_⟩
  intro p hpβ hpN κ B R K Nprev hH hA t ht
  have hG := hH.gauge
  have hN0 : N0 ≤ p.N := (le_max_left _ _).trans hpN
  have hN2 : N2 ≤ p.N := (le_max_right _ _).trans hpN
  have hNpos : 0 < p.N := p.N_pos
  have hN1' : 1 ≤ p.N := (Real.one_lt_exp_iff.2 one_pos).le.trans hG.N_ge
  have hlog : 1 ≤ Real.log p.N := hG.one_le_log_N
  have hM : p.M = Mβ := by rw [hMβ, Layer.LayerParams.M, hpβ]
  have hsm := h1 p hpβ R K Nprev hH
  have hXs : ContDiff ℝ (⊤ : ℕ∞) (R.X t) :=
    contDiff_of_phaseHypRing _ _ _ _ _ (hH.phase t ht).hx
  have hnu : 0 ≤ B.nu κ p.N := B.nu_nonneg κ hNpos.le
  set P : ℝ := p.N ^ (-1 + p.β) * p.N ^ (k : ℝ) with hPdef
  have hP : 0 ≤ P := mul_nonneg (Real.rpow_nonneg hNpos.le _) (Real.rpow_nonneg hNpos.le _)
  set P' : ℝ := Real.log p.N ^ |Cg| * B.nu κ p.N * P
  have hkey : p.N ^ (p.β + k) ≤ P' := hG.rpow_le_log_nu_mul k
  have hpiece : ∀ j ∈ Finset.range (p.M + 1),
      (ContDiff ℝ k (Layer.Pres2.realOm R.X p.N (piece Pr p R Nprev j) t) ∧
        HasCompactSupport (Layer.Pres2.realOm R.X p.N (piece Pr p R Nprev j) t)) ∧
      Analysis.cn k (Layer.Pres2.realOm R.X p.N (piece Pr p R Nprev j) t) ≤
        (if h : 1 ≤ j then max (C k j h) 0 else 0) * Real.log p.N ^ Ct * P' := by
    intro j hj
    rcases Nat.eq_zero_or_pos j with hj0 | hpos
    · subst hj0
      have hz : Layer.Pres2.realOm R.X p.N (piece Pr p R Nprev 0) t = fun _ ↦ 0 := by
        funext x; simp [piece, pieceFam, Layer.Pres2.realOm, Layer.Pres2.zero, Analysis.Pres.zero]
      rw [hz]
      refine ⟨⟨contDiff_const, HasCompactSupport.zero⟩, ?_⟩
      have h := Analysis.cn_smul (j := k) (g := fun _ ↦ (0 : ℝ)) 0
      simp only [mul_zero, abs_zero, zero_mul] at h
      rw [dite_eq_right (by omega), zero_mul, zero_mul]
      exact h.le
    · have hsmooth : ContDiff ℝ ∞ (Layer.Pres2.realOm R.X p.N (piece Pr p R Nprev j) t) := by
        unfold Layer.Pres2.realOm
        refine ContDiff.sum fun l _ ↦ ContDiff.sum fun q _ ↦ ?_
        obtain ⟨-, ⟨hs, -⟩, -⟩ := hsm j hpos t ht l q
        exact hs.mul (Real.contDiff_cos.comp ((contDiff_const.mul hXs).add contDiff_const))
      have hsupp : HasCompactSupport (Layer.Pres2.realOm R.X p.N (piece Pr p R Nprev j) t) := by
        obtain ⟨hsp, hball⟩ := layer_tsupport_subset_seedSupp_ring Pr p R K Nprev Cg hH t ht
        refine IsCompact.of_isClosed_subset (isCompact_closedBall (0 : R2) (p.gammaStar * p.ell))
          (isClosed_tsupport _) (closure_minimal (fun x hx ↦ by_contra fun h' ↦
            (Function.mem_support.mp hx) ?_) Metric.isClosed_closedBall)
        unfold Layer.Pres2.realOm
        refine Finset.sum_eq_zero fun l _ ↦ Finset.sum_eq_zero fun q _ ↦ ?_
        have hx' : x ∉ tsupport ((piece Pr p R Nprev j).om.g l q t) := fun h ↦
          h' (Metric.ball_subset_closedBall (hball ((hsp j hpos l q).2.1 h)))
        rw [image_eq_zero_of_notMem_tsupport hx', zero_mul]
      have hk : ContDiff ℝ k (Layer.Pres2.realOm R.X p.N (piece Pr p R Nprev j) t) :=
        hsmooth.of_le (by exact_mod_cast le_top)
      refine ⟨⟨hk, hsupp⟩, ?_⟩
      have hsize := hC k j hpos p hpβ hN0 R K Nprev hH hA
        (by have := Finset.mem_range.mp hj; omega) t ht
      have hcn := Layer.cn_le_max_of_cnorm_le hsize
      rw [dite_eq_left (show 1 ≤ j from hpos)]
      refine hcn.trans ?_
      have he0 : 0 < p.N ^ (-(p.β * ((j : ℝ) - 1))) := Real.rpow_pos_of_pos hNpos _
      have he : p.N ^ (-(p.β * ((j : ℝ) - 1))) ≤ 1 := by
        apply Real.rpow_le_one_of_one_le_of_nonpos hN1'
        have : (1 : ℝ) ≤ j := by exact_mod_cast hpos
        have := p.β_pos
        nlinarith
      have hmem : j ∈ Finset.range (Mβ + 1) := by rwa [← hM]
      exact Layer.max_mul_rpow_mul_le_of_le (hCj j hpos hmem) hlog
          (Real.rpow_nonneg hNpos.le _) hkey he0 he
  have hmemb : ∀ j ∈ Finset.range p.M, j + 1 ∈ Finset.range (p.M + 1) := fun j hj ↦
    Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; omega)
  obtain ⟨hcd, hcs, hsum⟩ := Layer.cn_finset_sum_le (Finset.range p.M)
    (fun j ↦ Layer.Pres2.realOm R.X p.N (piece Pr p R Nprev (j + 1)) t) k
    (fun j hj ↦ (hpiece (j + 1) (hmemb j hj)).1)
  have hpieces_cn : Analysis.cn k (omegaPiecesR Pr p R Nprev t) ≤ Ct * Real.log p.N ^ Ct * P' := by
    refine hsum.trans ?_
    calc ∑ j ∈ Finset.range p.M,
          Analysis.cn k (Layer.Pres2.realOm R.X p.N (piece Pr p R Nprev (j + 1)) t)
        ≤ ∑ j ∈ Finset.range p.M,
            (if h : 1 ≤ j + 1 then max (C k (j + 1) h) 0 else 0) * Real.log p.N ^ Ct * P' :=
          Finset.sum_le_sum fun j hj ↦ (hpiece (j + 1) (hmemb j hj)).2
      _ = Ct * Real.log p.N ^ Ct * P' := by
          rw [← Finset.sum_mul, ← Finset.sum_mul, hCt, hM, Finset.sum_range_succ']
          simp
  have hcorr := (h2 p hpβ hN2 R K Nprev hH hA t ht).1
  simp only [Nat.cast_zero, neg_zero, Real.rpow_zero, mul_one] at hcorr
  have hamp : R.growth t * p.thetaSeed ≤ 64 * p.thetaPark := by
    exact ((hA t ht).2).trans (by
      have hθ : (0 : ℝ) < p.thetaPark := p.thetaPark_pos
      nlinarith)
  have hpark : p.thetaPark ≤ P := by
    rw [hPdef]; unfold Layer.LayerParams.thetaPark
    exact le_mul_of_one_le_right (Real.rpow_nonneg hNpos.le _)
        (Real.one_le_rpow hN1' (Nat.cast_nonneg k))
  have := Layer.cnorm_pieces_add_corr_le (F := omegaPiecesR Pr p R Nprev t)
      (c := corrCoeffN Pr p R Nprev t) hcd hcs
    hχ.smooth hχc hlog hCt0 (by norm_num : (0 : ℝ) ≤ 64) hnu hP hpieces_cn hcorr hamp hpark
  rw [show Analysis.cn k χ₀ = cχ from rfl] at this
  change Analysis.cnorm k (fun x ↦
      omegaPiecesR Pr p R Nprev t x + corrCoeffN Pr p R Nprev t * χ₀ x) ≤ _
  simpa [hPdef, Layer.LayerParams.thetaPark, mul_assoc] using this

/-- Partial derivatives are additive on functions smooth on an open set. -/
private theorem corrector_residual_small_N_s_rd_1_aux_pd_add {S : Set R2}
    (hS : IsOpen S) {f g : R2 → ℝ}
    (hf : ContDiffOn ℝ ∞ f S)
    (hg : ContDiffOn ℝ ∞ g S) (i : Fin 2) (x : R2) (hx : x ∈ S) :
    ∂[i] (fun y ↦ f y + g y) x = ∂[i] f x + ∂[i] g x := by
  unfold PDE.partialDeriv
  rw [fderiv_fun_add (Ring3D.s_cyl_4_aux_ce_diffAt hS hf hx)
      (Ring3D.s_cyl_4_aux_ce_diffAt hS hg hx)]
  rfl

/-- Iterated partial derivatives are additive on functions smooth on an open set. -/
theorem corrector_residual_small_N_s_rd_1_aux_iter_add {S : Set R2} (hS : IsOpen S) {f g : R2 → ℝ}
    (hf : ContDiffOn ℝ ∞ f S)
    (hg : ContDiffOn ℝ ∞ g S) :
    ∀ (w : List (Fin 2)) (x : R2), x ∈ S →
      iteratedPartialDeriv w (fun y ↦ f y + g y) x = iteratedPartialDeriv w f x +
        iteratedPartialDeriv w g x
  | [], _, _ => rfl
  | i :: w, x, hx => by
      change ∂[i] (iteratedPartialDeriv w (fun y ↦ f y + g y)) x = _
      have hc := BoussinesqBlowup.Layer.iteratedPartialDeriv_congr_of_eqOn hS (fun y hy ↦
          corrector_residual_small_N_s_rd_1_aux_iter_add hS hf hg w y hy) [i] x hx
      simp only [iteratedPartialDeriv_word] at hc
      rw [hc]
      exact corrector_residual_small_N_s_rd_1_aux_pd_add hS
          (BoussinesqBlowup.Evolution.cnormOn_add_le_aux_smooth hS hf w)
          (BoussinesqBlowup.Evolution.cnormOn_add_le_aux_smooth hS hg w) i x hx

end EulerBlowup.Ring.Layer
