/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Analysis.CNorm.SumProd
import BoussinesqBlowup.Basic
import BoussinesqBlowup.Layer.Stage.StageProposition.Force
import EulerBlowup.Layer.Recipe.Tables

public import EulerBlowup.Layer.Stage.Residual.CorrectorBound

/-!
# The swirl gradient at the node

Proposition 4.9 (iv) for the swirl gradient on the ring (`siteGrad_gamLayer_approx_ring`): past a
threshold in `N`, the gradient of the layer swirl at the node is `-Θ ξ` up to a relative error
`C (log N) ^ C N ^ (-2β)` of `growth θ_seed |ξ|`. `siteGrad_gamLayer_approx_shifted_ring` keeps the
bound when the node is displaced, since the site gradient moves under translation by at most twice
the change of the derivative. Proposition 4.9 (iii) is in
`EulerBlowup.Layer.Stage.Residual.LayerSizes`, and the corrector residual is in
`EulerBlowup.Layer.Stage.Residual.CorrectorBound`.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff ENNReal NNReal
namespace EulerBlowup.Ring.Layer
open BoussinesqBlowup PDE
variable {κ : ℝ} {M : ℕ} {g : RingGeom} {B : NodeBackground g}

/-- Arithmetic absorbing `max (C L ^ C Q e f) 0` into `Ct L ^ Ct Q e f`. -/
private theorem prop49_iv_grad_ring_s_asm_4_aux_term5 {C Ct L Q e f : ℝ} (hC : max C 0 ≤ Ct)
    (hL : 1 ≤ L) (hQ : 0 ≤ Q)
    (he : 0 ≤ e) (hf : 0 ≤ f) : max (C * L ^ C * Q * e * f) 0 ≤ Ct * L ^ Ct * Q * e * f := by
  have hL0 : 0 ≤ L := zero_le_one.trans hL
  have hCt0 : 0 ≤ Ct := (le_max_right _ _).trans hC
  have hR : 0 ≤ Ct * L ^ Ct * Q * e * f :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hCt0 (Real.rpow_nonneg hL0 _)) hQ) he) hf
  refine max_le ?_ hR
  rcases le_or_gt 0 C with h | h
  · rw [max_eq_left h] at hC
    have hLC : L ^ C ≤ L ^ Ct := Real.rpow_le_rpow_of_exponent_le hL hC
    gcongr
  · have : C * L ^ C * Q * e * f ≤ 0 := by
      have h1 : 0 ≤ L ^ C * Q * e * f :=
        mul_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg hL0 _) hQ) he) hf
      nlinarith
    exact this.trans hR

/-- The layer swirl gradient at the node is `-Θ ξ` up to
`Kc (log N) ^ Kc growth θ_seed (1 + N ^ (-2β) |ξ|)`. -/
private theorem prop49_iv_grad_ring_s_asm_4_aux_core1 (g : RingGeom) (Pr : Layer.Profiles)
    (β Cg : ℝ) (hβ : 0 < β)
    (h470 : (∃ Nthr : ℝ, ∀ (m j : ℕ), m ≤ 1 → 2 ≤ j → ∃ C : ℝ, ∀ (p : Layer.LayerParams), p.β =
      β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K Nprev Cg → AmpBound p R → j ≤ p.M + 1 →
      ∀ t ∈ Icc B.tIn B.τ, ∀ (l : ℕ) (q : Fin 2),
        Analysis.cnorm m ((piece Pr p R Nprev j).th.g l q t) ≤
          ENNReal.ofReal (C * Real.log p.N ^ C * envScale p R (j - 1) t * Layer.lamPow p m *
            p.N ^ (-(2 * p.β))) ∧
        Analysis.cnorm m ((piece Pr p R Nprev j).om.g l q t) ≤
          ENNReal.ofReal (B.nu κ p.N * l * (C * Real.log p.N ^ C * envScale p R (j - 1) t *
            Layer.lamPow p m * p.N ^ (-(2 * p.β)))))) :
    ∃ Nthr Kc : ℝ, 0 ≤ Kc ∧ ∀ (p : Layer.LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K Nprev Cg → AmpBound p R →
      ∀ t ∈ Icc B.tIn B.τ,
        ‖Layer.siteGrad (gamLayer Pr p R Nprev t) +
          R.Theta (ramp Pr B Nprev) p.thetaSeed t • R.xi p.N t‖ ≤
          Kc * Real.log p.N ^ Kc * (R.growth t * p.thetaSeed) *
            (1 + p.N ^ (-(2 * p.β)) * ‖R.xi p.N t‖) := by
  classical
  obtain ⟨Nenv, henv⟩ := h470
  have h0 := piece_smooth_ring Pr β Cg
  choose C hC using henv
  set Mβ : ℕ := Nat.ceil (1 / β ^ 2) with hMβ
  set Csum : ℝ := ∑ j ∈ Finset.range (Mβ + 1),
    (if h : 2 ≤ j then max (C 0 j zero_le_one h) 0 + max (C 1 j le_rfl h) 0 else 0)
  have hterm0 : ∀ j, 0 ≤ (if h : 2 ≤
      j then max (C 0 j zero_le_one h) 0 + max (C 1 j le_rfl h) 0 else 0) :=
    fun j ↦ by
    split_ifs
    · exact add_nonneg (le_max_right _ _) (le_max_right _ _)
    · exact le_rfl
  have hCsum0 : 0 ≤ Csum := Finset.sum_nonneg fun j _ ↦ hterm0 j
  have hCj : ∀ j (h : 2 ≤ j), j ∈ Finset.range (Mβ + 1) →
      max (C 0 j zero_le_one h) 0 ≤ Csum ∧ max (C 1 j le_rfl h) 0 ≤ Csum := by
    intro j h hj
    have := Finset.single_le_sum
      (f := fun j ↦ if h : 2 ≤ j then max (C 0 j zero_le_one h) 0 + max (C 1 j le_rfl h) 0 else 0)
      (fun j _ ↦ hterm0 j) hj
    simp only [h, ↓reduceDIte] at this
    exact ⟨le_trans (le_add_of_nonneg_right (le_max_right _ _)) this,
      le_trans (le_add_of_nonneg_left (le_max_right _ _)) this⟩
  set Kβ : ℝ := (Mβ + 1) * ((2 : ℝ) ^ Mβ + 1) * 2 * 2 with hKβ
  have hKβ0 : 0 ≤ Kβ := by positivity
  refine ⟨Nenv, Kβ * Csum * 2 ^ Mβ + Csum, by positivity, ?_⟩
  intro p hpβ hpN κ B R K Nprev hH hA t ht
  have hG := hH.gauge
  have hNenv : Nenv ≤ p.N := hpN
  have hNpos : 0 < p.N := p.N_pos
  have hN1 : 1 ≤ p.N := (Real.one_lt_exp_iff.2 one_pos).le.trans hG.N_ge
  have hlog : 1 ≤ Real.log p.N := hG.one_le_log_N
  have hlog0 : 0 ≤ Real.log p.N := zero_le_one.trans hlog
  have hM : p.M = Mβ := by rw [hMβ, Layer.LayerParams.M, hpβ]
  have hX0 : R.X t 0 = 0 := X_apply_zero R hH.wf t ht
  have hsm := h0 p hpβ R K Nprev hH
  have hXd : Differentiable ℝ (R.X t) := (src_rows_smooth_ring_aux_X R t).differentiable (by simp)
  set GT : ℝ := R.growth t * p.thetaSeed
  have hGT0 : 0 ≤ GT := mul_nonneg (hA t ht).1 (Real.rpow_pos_of_pos hNpos _).le
  set ξn : ℝ := ‖R.xiN t‖
  have hxi : ‖R.xi p.N t‖ = p.N * ξn := by
    change ‖p.N • R.xiN t‖ = _
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hNpos]
  obtain ⟨hmain_d, hmain⟩ := siteGrad_main_piece_ring Pr p R Nprev t hX0
  have hM1 : 1 ≤ p.M := by rw [hM, hMβ]; exact Nat.one_le_ceil_iff.2 (by positivity)
  have hmode : ∀ j, j + 2 ≤ p.M → ∀ (l : ℕ) (q : Fin 2), l ≤ 2 ^ Mβ → ∀ i : Fin 2,
      Differentiable ℝ (fun y ↦ (piece Pr p R Nprev (j + 2)).th.g l q t y *
        Real.sin (Layer.Pres2.phase R.X p.N l q t y)) ∧
      |pd i (fun y ↦ (piece Pr p R Nprev (j + 2)).th.g l q t y *
        Real.sin (Layer.Pres2.phase R.X p.N l q t y)) 0| ≤
        Csum * Real.log p.N ^ Csum * GT * (1 + p.N ^ (-(2 * p.β)) * (p.N * 2 ^ Mβ * ξn)) := by
    intro j hj l q hl i
    have hpos : 1 ≤ j + 2 := by omega
    have hpos2 : 2 ≤ j + 2 := by omega
    obtain ⟨⟨hgs, hgc⟩, -, -, -⟩ := hsm (j + 2) hpos t ht l q
    have hgd : Differentiable ℝ ((piece Pr p R Nprev (j + 2)).th.g l q t) :=
      hgs.differentiable (by simp)
    have hsd : Differentiable ℝ (fun y ↦ Real.sin (Layer.Pres2.phase R.X p.N l q t y)) := by
      unfold Layer.Pres2.phase; exact ((hXd.const_mul _).add_const _).sin
    refine ⟨hgd.mul hsd, ?_⟩
    rw [pd_mul_sin_phase_zero_ring R p.N t hX0 l q (hgd 0) i]
    obtain ⟨hcn0, hcn1⟩ := Layer.abs_le_cn_zero_one hgs hgc i
    have hmem : j + 2 ∈ Finset.range (Mβ + 1) := Finset.mem_range.2 (by omega)
    obtain ⟨hC0le, hC1le⟩ := hCj (j + 2) hpos2 hmem
    have hjM : j + 2 ≤ p.M + 1 := by omega
    have hE0 := (hC 0 (j + 2) zero_le_one hpos2 p hpβ hNenv R K Nprev hH hA hjM t ht l q).1
    have hE1 := (hC 1 (j + 2) le_rfl hpos2 p hpβ hNenv R K Nprev hH hA hjM t ht l q).1
    have hb0 := Layer.cn_le_max_of_cnorm_le hE0
    have hb1 := Layer.cn_le_max_of_cnorm_le hE1
    have hes0 : 0 ≤ envScale p R (j + 2 - 1) t := by
      unfold envScale; exact mul_nonneg hGT0 (Real.rpow_nonneg hNpos.le _)
    have hes : envScale p R (j + 2 - 1) t ≤ GT := by
      unfold envScale
      refine mul_le_of_le_one_right hGT0 (Real.rpow_le_one_of_one_le_of_nonpos hN1 ?_)
      have hj1 : j + 2 - 1 = j + 1 := by omega
      rw [hj1]
      have : (0 : ℝ) ≤ (((j + 1 : ℕ) : ℝ) - 1) := by push_cast; linarith
      have := p.β_pos
      nlinarith
    have hlam0 : Layer.lamPow p 0 = 1 := by unfold Layer.lamPow; simp
    have hlam1 : Layer.lamPow p 1 = p.N ^ (2 * p.β) := by unfold Layer.lamPow; simp
    have hN2β : 0 ≤ p.N ^ (-(2 * p.β)) := Real.rpow_nonneg hNpos.le _
    have hcn0' : Analysis.cn 0 ((piece Pr p R Nprev (j + 2)).th.g l q t) ≤
        Csum * Real.log p.N ^ Csum * GT * p.N ^ (-(2 * p.β)) := by
      refine hb0.trans ((prop49_iv_grad_ring_s_asm_4_aux_term5 hC0le hlog hes0
        (by rw [hlam0]; exact zero_le_one) hN2β).trans ?_)
      rw [hlam0, mul_one]
      have hP0 : 0 ≤ Csum * Real.log p.N ^ Csum := mul_nonneg hCsum0 (Real.rpow_nonneg hlog0 _)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hes hP0) hN2β
    have hcn1' : Analysis.cn 1 ((piece Pr p R Nprev (j + 2)).th.g l q t) ≤
        Csum * Real.log p.N ^ Csum * GT * p.N ^ (2 * p.β) * p.N ^ (-(2 * p.β)) := by
      refine hb1.trans ((prop49_iv_grad_ring_s_asm_4_aux_term5 hC1le hlog hes0
        (by rw [hlam1]; positivity) hN2β).trans ?_)
      rw [hlam1]
      have hP0 : 0 ≤ Csum * Real.log p.N ^ Csum := mul_nonneg hCsum0 (Real.rpow_nonneg hlog0 _)
      exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hes hP0)
        (Real.rpow_nonneg hNpos.le _)) hN2β
    have hsin : |Real.sin (Analysis.slotPhase q)| ≤ 1 := Real.abs_sin_le_one _
    have hcos : |Real.cos (Analysis.slotPhase q)| ≤ 1 := Real.abs_cos_le_one _
    have hxi_i : |R.xiN t i| ≤ ξn := abs_apply_le_norm _ _
    have hl' : (l : ℝ) ≤ 2 ^ Mβ := by exact_mod_cast hl
    have hNN : p.N ^ (2 * p.β) * p.N ^ (-(2 * p.β)) = 1 := by cas
    set A : ℝ := Csum * Real.log p.N ^ Csum * GT * p.N ^ (-(2 * p.β)) with hAdef
    calc |pd i ((piece Pr p R Nprev (j + 2)).th.g l q t) 0 * Real.sin (Analysis.slotPhase q) +
          (piece Pr p R Nprev (j + 2)).th.g l q t 0 *
            (Real.cos (Analysis.slotPhase q) * (p.N * l * R.xiN t i))|
        ≤ |pd i ((piece Pr p R Nprev (j + 2)).th.g l q t) 0| * |Real.sin (Analysis.slotPhase q)| +
          |(piece Pr p R Nprev (j + 2)).th.g l q t 0| *
              (|Real.cos (Analysis.slotPhase q)| * (p.N * l * |R.xiN t i|)) := by
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos hNpos, Nat.abs_cast]
      _ ≤ Analysis.cn 1 ((piece Pr p R Nprev (j + 2)).th.g l q t) * 1 +
          Analysis.cn 0 ((piece Pr p R Nprev (j + 2)).th.g l q t) * (1 * (p.N * 2 ^ Mβ * ξn)) :=
          add_le_add (mul_le_mul hcn1 hsin (abs_nonneg _) (Analysis.cn_nonneg _ _))
            (mul_le_mul hcn0 (mul_le_mul hcos
              (mul_le_mul (mul_le_mul_of_nonneg_left hl' hNpos.le) hxi_i
                (abs_nonneg _) (by positivity))
              (by positivity) zero_le_one) (by positivity) (Analysis.cn_nonneg _ _))
      _ ≤ Csum * Real.log p.N ^ Csum * GT * p.N ^ (2 * p.β) * p.N ^ (-(2 * p.β)) * 1 +
          A * (1 * (p.N * 2 ^ Mβ * ξn)) :=
          add_le_add (mul_le_mul_of_nonneg_right hcn1' zero_le_one)
            (mul_le_mul_of_nonneg_right hcn0' (by positivity))
      _ = Csum * Real.log p.N ^ Csum * GT * (1 + p.N ^ (-(2 * p.β)) * (p.N * 2 ^ Mβ * ξn)) := by
          rw [hAdef]; linear_combination (Csum * Real.log p.N ^ Csum * GT) * hNN
  set Tb : ℝ := Csum * Real.log p.N ^ Csum * GT *
      (1 + p.N ^ (-(2 * p.β)) * (p.N * 2 ^ Mβ * ξn)) with hTb
  set F : ℕ → R2 → ℝ := fun j ↦ Layer.Pres2.realTh R.X p.N (piece Pr p R Nprev (j + 2)) t with hFdef
  have hlayer : gamLayer Pr p R Nprev t =
      fun y ↦ Layer.Pres2.realTh R.X p.N (piece Pr p R Nprev 1) t y +
        ∑ j ∈ Finset.range (p.M - 1), F j y := by
    funext y
    unfold gamLayer gamUpTo
    have hrange : Finset.range p.M = Finset.range (p.M - 1 + 1) := by rw [Nat.sub_add_cancel hM1]
    rw [hrange, Finset.sum_range_succ']
    simp only [hFdef, add_assoc, Nat.reduceAdd, zero_add]
    ring
  have hFj : ∀ j ∈ Finset.range (p.M - 1), Differentiable ℝ (F j) ∧
      ‖Layer.siteGrad (F j)‖ ≤ ((2 : ℝ) ^ Mβ + 1) * 2 * 2 * Tb := by
    intro j hj
    have hj2 : j + 2 ≤ p.M := by have := Finset.mem_range.1 hj; omega
    have hpos : 1 ≤ j + 2 := by omega
    obtain ⟨hLth, -⟩ := piece_bands_ring Pr p R Nprev (j + 2) hpos
    have hLle : (piece Pr p R Nprev (j + 2)).th.L ≤ 2 ^ Mβ :=
      hLth.trans (Nat.pow_le_pow_right (by norm_num) (by omega))
    set s : Finset (ℕ × Fin 2) :=
      Finset.range ((piece Pr p R Nprev (j + 2)).th.L + 1) ×ˢ Finset.univ with hs
    set mode : ℕ × Fin 2 → R2 → ℝ := fun lq y ↦
      (piece Pr p R Nprev (j + 2)).th.g lq.1 lq.2 t y *
        Real.sin (Layer.Pres2.phase R.X p.N lq.1 lq.2 t y) with hmode_def
    have hFeq : F j = fun y ↦ ∑ lq ∈ s, mode lq y := by
      funext y; simp only [hFdef, Layer.Pres2.realTh, hs, Finset.sum_product, hmode_def]
    have hl_of : ∀ lq ∈ s, lq.1 ≤ 2 ^ Mβ := fun lq hlq ↦ by
      have := Finset.mem_range.1 (Finset.mem_product.1 hlq).1; omega
    have hmodes : ∀ lq ∈ s, Differentiable ℝ (mode lq) := fun lq hlq ↦
      (hmode j hj2 lq.1 lq.2 (hl_of lq hlq) 0).1
    obtain ⟨hdiff, hsg⟩ := Layer.siteGrad_finset_sum s mode hmodes
    rw [hFeq]
    refine ⟨hdiff, ?_⟩
    rw [hsg]
    refine (norm_sum_le _ _).trans ?_
    have hcard : (s.card : ℝ) ≤ (2 ^ Mβ + 1) * 2 := by
      rw [hs, Finset.card_product, Finset.card_range, Finset.card_univ, Fintype.card_fin]
      have : (piece Pr p R Nprev (j + 2)).th.L + 1 ≤ 2 ^ Mβ + 1 := by omega
      exact_mod_cast Nat.mul_le_mul_right 2 this
    calc ∑ lq ∈ s, ‖Layer.siteGrad (mode lq)‖ ≤ ∑ lq ∈ s,
          2 * Tb := Finset.sum_le_sum fun lq hlq ↦ by
            refine (Layer.norm_siteGrad_le _).trans ?_
            have h0' := (hmode j hj2 lq.1 lq.2 (hl_of lq hlq) 0).2
            have h1' := (hmode j hj2 lq.1 lq.2 (hl_of lq hlq) 1).2
            simp only [hmode_def] at h0' h1' ⊢
            linarith
      _ = s.card * (2 * Tb) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 ^ Mβ + 1) * 2 * (2 * Tb) := mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = (2 ^ Mβ + 1) * 2 * 2 * Tb := by ring
  have htot : ‖Layer.siteGrad (gamLayer Pr p R Nprev t) +
      R.Theta (ramp Pr B Nprev) p.thetaSeed t • R.xi p.N t‖
      ≤ Kβ * Tb := by
    rw [hlayer]
    obtain ⟨hdS, hsgS⟩ := Layer.siteGrad_finset_sum (Finset.range (p.M - 1)) F
        (fun j hj ↦ (hFj j hj).1)
    rw [Layer.siteGrad_add (hmain_d 0) (hdS 0), hmain, hsgS]
    have hcancel : -(R.Theta (ramp Pr B Nprev) p.thetaSeed t) • R.xi p.N t
        + ∑ j ∈ Finset.range (p.M - 1), Layer.siteGrad (F j) +
          R.Theta (ramp Pr B Nprev) p.thetaSeed t • R.xi p.N t
        = ∑ j ∈ Finset.range (p.M - 1), Layer.siteGrad (F j) := by norm_num
    rw [hcancel]
    refine (norm_sum_le _ _).trans ?_
    have hcount : ((Finset.range (p.M - 1)).card : ℝ) ≤ Mβ + 1 := by
      rw [Finset.card_range]
      have : p.M - 1 ≤ Mβ + 1 := by omega
      exact_mod_cast this
    calc ∑ j ∈ Finset.range (p.M - 1), ‖Layer.siteGrad (F j)‖
        ≤ ∑ j ∈ Finset.range (p.M - 1), ((2 : ℝ) ^ Mβ + 1) * 2 * 2 * Tb :=
          Finset.sum_le_sum fun j hj ↦ (hFj j hj).2
      _ = (Finset.range (p.M - 1)).card * (((2 : ℝ) ^ Mβ + 1) * 2 * 2 * Tb) := by norm_num
      _ ≤ (Mβ + 1) * (((2 : ℝ) ^ Mβ + 1) * 2 * 2 * Tb) :=
        mul_le_mul_of_nonneg_right hcount (by positivity)
      _ = Kβ * Tb := by rw [hKβ]; ring
  refine htot.trans ?_
  rw [hxi, hTb]
  have hpowlog : Real.log p.N ^ Csum ≤ Real.log p.N ^ (Kβ * Csum * 2 ^ Mβ + Csum) :=
    Real.rpow_le_rpow_of_exponent_le hlog (by
      have :=
        mul_nonneg (mul_nonneg hKβ0 hCsum0) (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) Mβ); linarith)
  have h2M : (1 : ℝ) ≤ 2 ^ Mβ := one_le_pow₀ (by norm_num)
  have hterm : 1 + p.N ^ (-(2 * p.β)) * (p.N * 2 ^ Mβ * ξn) ≤
      2 ^ Mβ * (1 + p.N ^ (-(2 * p.β)) * (p.N * ξn)) := by
    linarith
  calc Kβ * (Csum * Real.log p.N ^ Csum * GT * (1 + p.N ^ (-(2 * p.β)) * (p.N * 2 ^ Mβ * ξn)))
      ≤ Kβ * (Csum * Real.log p.N ^ (Kβ * Csum * 2 ^ Mβ + Csum) * GT *
          (2 ^ Mβ * (1 + p.N ^ (-(2 * p.β)) * (p.N * ξn)))) := by
        gcongr
    _ = (Kβ * Csum * 2 ^ Mβ) * Real.log p.N ^ (Kβ * Csum * 2 ^ Mβ + Csum) * GT *
          (1 + p.N ^ (-(2 * p.β)) * (p.N * ξn)) := by ring
    _ ≤ (Kβ * Csum * 2 ^ Mβ + Csum) * Real.log p.N ^ (Kβ * Csum * 2 ^ Mβ + Csum) * GT *
          (1 + p.N ^ (-(2 * p.β)) * (p.N * ξn)) := by
        gcongr
        linarith

/-- The layer swirl gradient at the node is `-Θ ξ` up to
`C (log N) ^ C N ^ (-2β) growth θ_seed |ξ|`. -/
private theorem prop49_iv_grad_ring_s_asm_4_aux_final2 (g : RingGeom)
    (Pr : Layer.Profiles) (β Cg : ℝ)
    (h470 : ∃ Nthr : ℝ, ∀ (m j : ℕ), m ≤ 1 → 2 ≤ j → ∃ C : ℝ, ∀ (p : Layer.LayerParams), p.β =
      β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K Nprev Cg → AmpBound p R → j ≤ p.M + 1 →
      ∀ t ∈ Icc B.tIn B.τ, ∀ (l : ℕ) (q : Fin 2),
        Analysis.cnorm m ((piece Pr p R Nprev j).th.g l q t) ≤
          ENNReal.ofReal (C * Real.log p.N ^ C * envScale p R (j - 1) t * Layer.lamPow p m *
            p.N ^ (-(2 * p.β))) ∧
        Analysis.cnorm m ((piece Pr p R Nprev j).om.g l q t) ≤
          ENNReal.ofReal (B.nu κ p.N * l * (C * Real.log p.N ^ C * envScale p R (j - 1) t *
            Layer.lamPow p m * p.N ^ (-(2 * p.β))))) :
    ∃ Nthr C : ℝ, ∀ (p : Layer.LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K Nprev Cg → AmpBound p R →
      ∀ t ∈ Icc B.tIn B.τ,
        ‖Layer.siteGrad (gamLayer Pr p R Nprev t) +
          R.Theta (ramp Pr B Nprev) p.thetaSeed t • R.xi p.N t‖ ≤
          C * Real.log p.N ^ C * p.N ^ (-(2 * p.β)) *
            (R.growth t * p.thetaSeed * ‖R.xi p.N t‖) := by
  classical
  by_cases hβ : 0 < β
  swap
  · exact ⟨0, 0, fun p hpβ _ ↦ absurd (hpβ ▸ p.β_pos) hβ⟩
  obtain ⟨Nthr, Kc, hKc0, hcore⟩ := prop49_iv_grad_ring_s_asm_4_aux_core1 g Pr β Cg hβ h470
  refine ⟨Nthr, 3 * Kc, fun p hpβ hpN κ B R K Nprev hH hA t ht ↦ ?_⟩
  have h := hcore p hpβ hpN R K Nprev hH hA t ht
  have hG := hH.gauge
  have hNpos : 0 < p.N := p.N_pos
  have hN1 : 1 ≤ p.N := (Real.one_lt_exp_iff.2 one_pos).le.trans hG.N_ge
  have hlog : 1 ≤ Real.log p.N := hG.one_le_log_N
  have hGT0 : 0 ≤ R.growth t * p.thetaSeed :=
    mul_nonneg (hA t ht).1 (Real.rpow_pos_of_pos hNpos _).le
  have hξhalf : 1 / 2 ≤ ‖R.xiN t‖ := by
    have h1 := (hH.stretch t ht).1
    have h2 : (1 / 2 : ℝ) ≤ (2 : ℝ) ^ (-(1 / 2 : ℝ)) := by cega
    exact h2.trans h1
  have hxi : ‖R.xi p.N t‖ = p.N * ‖R.xiN t‖ := by
    change ‖p.N • R.xiN t‖ = _
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hNpos]
  have hkey : 1 ≤ 2 * (p.N ^ (-(2 * p.β)) * ‖R.xi p.N t‖) := by
    rw [hxi]
    have h1 : 1 ≤ p.N ^ (1 - 2 * p.β) := Real.one_le_rpow hN1 (by linarith [p.β_le])
    have h2 : p.N ^ (1 - 2 * p.β) = p.N ^ (-(2 * p.β)) * p.N := by
      rw [show (1 : ℝ) - 2 * p.β = -(2 * p.β) + 1 by ring, Real.rpow_add hNpos, Real.rpow_one]
    have h3 : 0 ≤ p.N ^ (-(2 * p.β)) * p.N := by positivity
    calc (1 : ℝ) ≤ p.N ^ (-(2 * p.β)) * p.N := by rw [← h2]; exact h1
      _ ≤ p.N ^ (-(2 * p.β)) * p.N * (2 * ‖R.xiN t‖) := le_mul_of_one_le_right h3 (by linarith)
      _ = 2 * (p.N ^ (-(2 * p.β)) * (p.N * ‖R.xiN t‖)) := by ring
  have hsum : 1 + p.N ^ (-(2 * p.β)) * ‖R.xi p.N t‖ ≤ 3 * (p.N ^ (-(2 * p.β)) * ‖R.xi p.N t‖) := by
    linarith
  have hLmono : Real.log p.N ^ Kc ≤ Real.log p.N ^ (3 * Kc) :=
    Real.rpow_le_rpow_of_exponent_le hlog (by linarith)
  calc ‖Layer.siteGrad (gamLayer Pr p R Nprev t) +
        R.Theta (ramp Pr B Nprev) p.thetaSeed t • R.xi p.N t‖
      ≤ Kc * Real.log p.N ^ Kc * (R.growth t * p.thetaSeed) *
        (1 + p.N ^ (-(2 * p.β)) * ‖R.xi p.N t‖) := h
    _ ≤ Kc * Real.log p.N ^ Kc * (R.growth t * p.thetaSeed) *
        (3 * (p.N ^ (-(2 * p.β)) * ‖R.xi p.N t‖)) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = (3 * Kc) * Real.log p.N ^ Kc * p.N ^ (-(2 * p.β)) *
        (R.growth t * p.thetaSeed * ‖R.xi p.N t‖) := by ring
    _ ≤ (3 * Kc) * Real.log p.N ^ (3 * Kc) * p.N ^ (-(2 * p.β)) *
        (R.growth t * p.thetaSeed * ‖R.xi p.N t‖) := by
        have : 0 ≤ p.N ^ (-(2 * p.β)) * (R.growth t * p.thetaSeed * ‖R.xi p.N t‖) := by positivity
        have h2 := mul_le_mul_of_nonneg_left hLmono (by positivity : (0 : ℝ) ≤ 3 * Kc)
        calc (3 * Kc) * Real.log p.N ^ Kc * p.N ^ (-(2 * p.β)) * (R.growth t *
            p.thetaSeed * ‖R.xi p.N t‖)
            = ((3 * Kc) * Real.log p.N ^ Kc) *
              (p.N ^ (-(2 * p.β)) * (R.growth t * p.thetaSeed * ‖R.xi p.N t‖)) := by ring
          _ ≤ ((3 * Kc) * Real.log p.N ^ (3 * Kc)) *
              (p.N ^ (-(2 * p.β)) * (R.growth t * p.thetaSeed * ‖R.xi p.N t‖)) :=
              mul_le_mul_of_nonneg_right h2 this
          _ = _ := by ring

/-- Proposition 4.9 (iv) for the swirl gradient on the ring: past a threshold in `N`, the gradient
of the layer swirl at the node is `-Θ ξ` up to a relative error `C (log N) ^ C N ^ (-2β)` of
`growth θ_seed |ξ|`. -/
theorem siteGrad_gamLayer_approx_ring (g : RingGeom) (Pr : Layer.Profiles) (β Cg : ℝ)
    (hCg : 0 ≤ Cg) :
    ∃ Nthr C : ℝ, ∀ (p : Layer.LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K Nprev Cg → AmpBound p R →
      ∀ t ∈ Icc B.tIn B.τ,
        ‖Layer.siteGrad (gamLayer Pr p R Nprev t) +
          R.Theta (ramp Pr B Nprev) p.thetaSeed t • R.xi p.N t‖ ≤
          C * Real.log p.N ^ C * p.N ^ (-(2 * p.β)) *
            (R.growth t * p.thetaSeed * ‖R.xi p.N t‖) := by
  exact prop49_iv_grad_ring_s_asm_4_aux_final2 g Pr β Cg
      (cnorm_recipe_piece_le_prev_envScale_ring g Pr β Cg hCg)

/-- The site gradient of a translate `f (d + ·)` is the gradient of `f` at `d`. -/
private theorem prop49_node_grad_ring_s_cyl_3_aux_siteGrad_shift (f : R2 → ℝ) (d : R2)
    (hf : DifferentiableAt ℝ f d) :
    Layer.siteGrad (fun y ↦ f (d + y)) = (fderiv ℝ f d (e 0)) • e 0 +
      (fderiv ℝ f d (e 1)) • e 1 := by
  have hcomp : (fun y ↦ f (d + y)) = f ∘ (fun y ↦ d + y) := rfl
  have hd : HasFDerivAt (fun y : R2 ↦ d + y) (ContinuousLinearMap.id ℝ R2) 0 :=
    (hasFDerivAt_id (0 : R2)).const_add d
  have hfd : fderiv ℝ (fun y ↦ f (d + y)) 0 = fderiv ℝ f d := by
    rw [hcomp, fderiv_comp 0 (by simpa using hf) hd.differentiableAt, hd.fderiv]
    simp
  unfold Layer.siteGrad pd
  rw [hfd]

/-- The site gradient moves under translation by at most twice the change of the derivative. -/
private theorem prop49_node_grad_ring_s_cyl_3_aux_siteGrad_disp (f : R2 → ℝ) (d : R2)
    (hf0 : DifferentiableAt ℝ f 0)
    (hfd : DifferentiableAt ℝ f d) :
    ‖Layer.siteGrad (fun y ↦ f (d + y)) - Layer.siteGrad f‖ ≤ 2 * ‖fderiv ℝ f d -
      fderiv ℝ f 0‖ := by
  have h0 : Layer.siteGrad f = (fderiv ℝ f 0 (e 0)) • e 0 + (fderiv ℝ f 0 (e 1)) • e 1 := by
    have := prop49_node_grad_ring_s_cyl_3_aux_siteGrad_shift f 0 hf0
    simpa using this
  rw [prop49_node_grad_ring_s_cyl_3_aux_siteGrad_shift f d hfd, h0]
  have e1 : (fderiv ℝ f d (e 0)) • e 0 + (fderiv ℝ f d (e 1)) • e 1 -
      ((fderiv ℝ f 0 (e 0)) • e 0 + (fderiv ℝ f 0 (e 1)) • e 1) =
      ((fderiv ℝ f d - fderiv ℝ f 0) (e 0)) • (e 0 : R2) +
        ((fderiv ℝ f d - fderiv ℝ f 0) (e 1)) • e 1 := by
    simp only [sub_apply, sub_smul]; abel
  rw [e1]
  refine (BoussinesqBlowup.norm_smul_e_add_smul_e_le _ _).trans ?_
  have he : ∀ i : Fin 2, ‖(e i : R2)‖ = 1 := fun i ↦ by simp [e]
  have h1 : ∀ i : Fin 2, |(fderiv ℝ f d - fderiv ℝ f 0) (e i)| ≤ ‖fderiv ℝ f d - fderiv ℝ f 0‖ := by
    intro i
    rw [← Real.norm_eq_abs]
    exact ((fderiv ℝ f d - fderiv ℝ f 0).le_opNorm (e i)).trans (by rw [he i, mul_one])
  linarith [h1 0, h1 1]

/-- A `C^2` bound bounds every second partial derivative pointwise. -/
private theorem prop49_node_grad_ring_s_cyl_3_aux_pt2 {f : R2 → ℝ} {Bb : ℝ} (hB : 0 ≤ Bb)
    (h : Analysis.cnorm 2 f ≤ ENNReal.ofReal Bb) (a i : Fin 2)
    (x : R2) : |iteratedPartialDeriv [a, i] f x| ≤ Bb := by
  have hle : (‖iteratedPartialDeriv [a, i] f x‖₊ : ENNReal) ≤ ENNReal.ofReal Bb := by
    refine le_trans ?_ h
    unfold Analysis.cnorm
    exact le_iSup_of_le [a, i] (le_iSup_of_le (by simp) (le_iSup_of_le x le_rfl))
  have h2 : ‖iteratedPartialDeriv [a, i] f x‖ ≤ Bb :=
    (ENNReal.ofReal_le_ofReal_iff hB).1 ((ofReal_norm _).trans_le hle)
  rwa [Real.norm_eq_abs] at h2

/-- A `C^2` bound `Bb` makes the derivative `4 Bb`-Lipschitz from the node. -/
private theorem prop49_node_grad_ring_s_cyl_3_aux_gradLip {f : R2 → ℝ} (hf : ContDiff ℝ ∞ f)
    {Bb : ℝ} (hB : 0 ≤ Bb)
    (h : Analysis.cnorm 2 f ≤ ENNReal.ofReal Bb) (d : R2) :
    ‖fderiv ℝ f d - fderiv ℝ f 0‖ ≤ 4 * Bb * ‖d‖ := by
  have hpt := prop49_node_grad_ring_s_cyl_3_aux_pt2 hB h
  have hcomp : ∀ i : Fin 2, |(fderiv ℝ f d - fderiv ℝ f 0) (e i)| ≤ 2 * Bb * ‖d‖ := by
    intro i
    have hpi : ContDiff ℝ ∞ (iteratedPartialDeriv [i] f) :=
      contDiff_top_iteratedPartialDeriv (by exact_mod_cast hf) [i]
    have hdiff : ∀ x, DifferentiableAt ℝ (iteratedPartialDeriv [i] f) x := fun x ↦
      hpi.differentiable (by simp) x
    have hderiv : ∀ x ∈ Metric.closedBall (0 : R2) ‖d‖,
        HasFDerivWithinAt (iteratedPartialDeriv [i] f) (fderiv ℝ (iteratedPartialDeriv [i] f) x)
          (Metric.closedBall (0 : R2) ‖d‖) x := fun x _ ↦ (hdiff x).hasFDerivAt.hasFDerivWithinAt
    have hbound : ∀ x ∈ Metric.closedBall (0 : R2) ‖d‖,
        ‖fderiv ℝ (iteratedPartialDeriv [i] f) x‖ ≤ 2 * Bb := by
      intro x _
      refine (BoussinesqBlowup.norm_le_abs_apply_e_add _).trans ?_
      have e0 : fderiv ℝ (iteratedPartialDeriv [i] f) x (e 0) =
          iteratedPartialDeriv [0, i] f x := rfl
      have e1 : fderiv ℝ (iteratedPartialDeriv [i] f) x (e 1) =
          iteratedPartialDeriv [1, i] f x := rfl
      rw [e0, e1]
      linarith [hpt 0 i x, hpt 1 i x]
    have hd' : d ∈ Metric.closedBall (0 : R2) ‖d‖ := by norm_num
    have hmv :=
      (convex_closedBall (0 : R2) ‖d‖).norm_image_sub_le_of_norm_hasFDerivWithin_le hderiv hbound
      (Metric.mem_closedBall_self (norm_nonneg d)) hd'
    have eΔ : (fderiv ℝ f d - fderiv ℝ f 0) (e i) = iteratedPartialDeriv [i] f d -
        iteratedPartialDeriv [i] f 0 := rfl
    rw [eΔ, ← Real.norm_eq_abs]
    calc ‖iteratedPartialDeriv [i] f d - iteratedPartialDeriv [i] f 0‖ ≤ 2 * Bb * ‖d - 0‖ := hmv
      _ = 2 * Bb * ‖d‖ := by rw [sub_zero]
  refine (BoussinesqBlowup.norm_le_abs_apply_e_add _).trans ?_
  linarith [hcomp 0, hcomp 1]

/-- The swirl gradient bound of `siteGrad_gamLayer_approx_ring` survives a displacement of the node
by `|d| ≤ N ^ (-2 + 9β/4)`. -/
theorem siteGrad_gamLayer_approx_shifted_ring (g : RingGeom) (Pr : Layer.Profiles) (β Cg : ℝ)
    (hCg : 0 ≤ Cg) :
    ∃ Nthr C : ℝ, ∀ (p : Layer.LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K Nprev Cg → AmpBound p R →
      ∀ t ∈ Icc B.tIn B.τ, ∀ d : R2, ‖d‖ ≤ p.N ^ (-2 + 9 / 4 * p.β) →
        ‖Layer.siteGrad (fun y ↦ gamLayer Pr p R Nprev t (d + y)) +
          R.Theta (ramp Pr B Nprev) p.thetaSeed t • R.xi p.N t‖ ≤
          C * Real.log p.N ^ C * p.N ^ (-(2 * p.β)) *
            (R.growth t * p.thetaSeed * ‖R.xi p.N t‖) := by
  classical
  by_cases hβ : 0 < β ∧ β ≤ 1 / 80
  swap
  · refine ⟨0, 0, fun p hpβ _ ↦ ?_⟩
    exact absurd ⟨hpβ ▸ p.β_pos, hpβ ▸ p.β_le⟩ hβ
  obtain ⟨hβ0, hβ1⟩ := hβ
  obtain ⟨N1, C1, h1⟩ := siteGrad_gamLayer_approx_ring g Pr β Cg hCg
  obtain ⟨N2, hsz⟩ := prop49_node_grad_ring_s_cyl_3_aux_sizeT g Pr β Cg hCg
  have h2 : ∀ j : ℕ, ∃ C : ℝ, 1 ≤ j → ∀ (p : Layer.LayerParams), p.β = β → N2 ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K Nprev Cg → AmpBound p R → j ≤ p.M + 1 → ∀ t ∈ Icc B.tIn B.τ,
        Analysis.cnorm 2 (Layer.Pres2.realTh R.X p.N (piece Pr p R Nprev j) t) ≤
          ENNReal.ofReal (C * Real.log p.N ^ C * envScale p R j t * p.N ^ ((2 : ℕ) : ℝ)) := by
    intro j
    by_cases hj : 1 ≤ j
    · obtain ⟨C, hC⟩ := hsz 2 j hj
      exact ⟨C, fun _ ↦ hC⟩
    · exact ⟨0, fun h ↦ absurd h hj⟩
  choose Cf hCf using h2
  set Mβ : ℕ := Nat.ceil (1 / β ^ 2) with hMβ
  set Cbig : ℝ := ∑ j ∈ Finset.range (Mβ + 2), |Cf j| with hCbig
  have hCbig0 : 0 ≤ Cbig := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hCle : ∀ j ≤ Mβ + 1, Cf j ≤ Cbig := fun j hj ↦
    (le_abs_self _).trans (Finset.single_le_sum (f := fun j' ↦ |Cf j'|) (fun _ _ ↦ abs_nonneg _)
      (Finset.mem_range.mpr (by omega)))
  set Ash : ℝ := 8 * Real.sqrt 2 * ((Mβ : ℝ) + 1) * Cbig with hAsh
  have hAsh0 : 0 ≤ Ash := by rw [hAsh]; positivity
  obtain ⟨N3, hN3⟩ := Layer.polylog_absorb Ash Cbig (1 - 17 * β / 4) (by linarith)
  set Cfin : ℝ := |C1| + 1 with hCfin
  clear_value Cbig Ash Cfin
  refine ⟨max (max N1 N2) (max N3 (Real.exp 1)), Cfin, ?_⟩
  intro p hpβ hN κ B R K Nprev hH hA t ht d hd
  have hN1' : N1 ≤ p.N := ((le_max_left _ _).trans (le_max_left _ _)).trans hN
  have hN2' : N2 ≤ p.N := ((le_max_right _ _).trans (le_max_left _ _)).trans hN
  have hN3' : N3 ≤ p.N := ((le_max_left _ _).trans (le_max_right _ _)).trans hN
  have hM : p.M = Mβ := by rw [hMβ, Layer.LayerParams.M, hpβ]
  have hNe : Real.exp 1 ≤ p.N := hH.gauge.N_ge
  have hNpos : 0 < p.N := p.N_pos
  have hN1 : 1 ≤ p.N := le_trans (by linarith [Real.add_one_le_exp (1 : ℝ)]) hNe
  have hlog : 1 ≤ Real.log p.N := hH.gauge.one_le_log_N
  have hlogpos : 0 < Real.log p.N := by linarith
  have hPH := hH.phase t ht
  have hXs : ContDiff ℝ (⊤ : ℕ∞) (R.X t) := contDiff_of_phaseHypRing _ _ _ _ _ hPH.hx
  set X : ℝ := R.growth t * p.thetaSeed with hXdef
  have hX0 : 0 ≤ X := by
    rw [hXdef]; unfold Layer.LayerParams.thetaSeed
    exact mul_nonneg (hA t ht).1 (Real.rpow_nonneg hNpos.le _)
  have hξ : Real.sqrt 2⁻¹ * p.N ≤ ‖R.xi p.N t‖ := by
    have hs := (hH.stretch t ht).1
    have hxi : ‖R.xi p.N t‖ = p.N * ‖R.xiN t‖ := by
      unfold NodeRecipeKin.xi; rw [norm_smul, Real.norm_eq_abs, abs_of_pos hNpos]
    rw [hxi]
    have h2 : Real.sqrt 2⁻¹ = (2 : ℝ) ^ (-(1 / 2 : ℝ)) := by
      rw [Real.sqrt_eq_rpow, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num)]
    rw [h2]; nlinarith [Real.rpow_nonneg (show (0 : ℝ) ≤ 2 by norm_num) (-(1/2 : ℝ))]
  have hnode := h1 p hpβ hN1' R K Nprev hH hA t ht
  have hΓfun : gamLayer Pr p R Nprev t = fun x ↦
      ∑ j ∈ Finset.range p.M, Layer.Pres2.realTh R.X p.N (piece Pr p R Nprev (j + 1)) t x := by rfl
  have hsm := piece_smooth_ring Pr β Cg
  have hpiece_smooth : ∀ j, 1 ≤ j →
      ContDiff ℝ ∞ (Layer.Pres2.realTh R.X p.N (piece Pr p R Nprev j) t) := by
    intro j hj
    have : Layer.Pres2.realTh R.X p.N (piece Pr p R Nprev j) t = fun x ↦
        ∑ l ∈ Finset.range ((piece Pr p R Nprev j).th.L + 1), ∑ q : Fin 2,
          (piece Pr p R Nprev j).th.g l q t x *
            Real.sin (Layer.Pres2.phase R.X p.N l q t x) := by rfl
    rw [this]
    refine ContDiff.sum fun l _ ↦ ContDiff.sum fun q _ ↦ ?_
    have hg := (hsm p hpβ R K Nprev hH j hj t ht l q).1.1
    have hsin : ContDiff ℝ (⊤ : ℕ∞) (fun y ↦ Real.sin (Layer.Pres2.phase R.X p.N l q t y)) := by
      unfold Layer.Pres2.phase
      exact Real.contDiff_sin.comp (((contDiff_const.mul hXs)).add contDiff_const)
    exact hg.mul hsin
  have hΓs : ContDiff ℝ ∞ (gamLayer Pr p R Nprev t) := by
    rw [hΓfun]; exact ContDiff.sum fun j _ ↦ hpiece_smooth (j + 1) (by omega)
  set Bt : ℝ := ((Mβ : ℝ) + 1) * (Cbig * Real.log p.N ^ Cbig * X * p.N ^ ((2 : ℕ) : ℝ)) with hBt
  have hLC : 0 ≤ Real.log p.N ^ Cbig := Real.rpow_nonneg hlogpos.le _
  have hb1 : 0 ≤ Cbig * Real.log p.N ^ Cbig * X * p.N ^ ((2 : ℕ) : ℝ) := by positivity
  have hBt0 : 0 ≤ Bt := by rw [hBt]; positivity
  have henv : ∀ j, 1 ≤ j → envScale p R j t ≤ X := by
    intro j hj
    rw [hXdef]; unfold envScale
    have h1 : p.N ^ (-(p.β * ((j : ℝ) - 1))) ≤ 1 := by
      apply Real.rpow_le_one_of_one_le_of_nonpos hN1
      have : (1 : ℝ) ≤ j := by exact_mod_cast hj
      have := p.β_pos
      nlinarith
    calc R.growth t * p.thetaSeed * p.N ^ (-(p.β * ((j : ℝ) - 1))) ≤ R.growth t * p.thetaSeed * 1 :=
          mul_le_mul_of_nonneg_left h1 hX0
      _ = _ := mul_one _
  have hcn_piece : ∀ j ∈ Finset.range p.M,
      Analysis.cnorm 2 (Layer.Pres2.realTh R.X p.N (piece Pr p R Nprev (j + 1)) t) ≤
        ENNReal.ofReal (Cbig * Real.log p.N ^ Cbig * X * p.N ^ ((2 : ℕ) : ℝ)) := by
    intro j hjm
    have hjM : j + 1 ≤ Mβ + 1 := by have := Finset.mem_range.mp hjm; omega
    have h := hCf (j + 1) (by omega) p hpβ hN2' R K Nprev hH hA (by omega) t ht
    refine h.trans (ENNReal.ofReal_le_ofReal ?_)
    have k1 : Cf (j + 1) * Real.log p.N ^ Cf (j + 1) ≤ Cbig * Real.log p.N ^ Cbig :=
      BoussinesqBlowup.mul_rpow_le_mul_rpow_of_le (max_le (hCle (j + 1) hjM) hCbig0) hlog
    have henv0 : 0 ≤ envScale p R (j + 1) t := by
      unfold envScale; exact mul_nonneg hX0 (Real.rpow_nonneg hNpos.le _)
    calc Cf (j + 1) * Real.log p.N ^ Cf (j + 1) * envScale p R (j + 1) t * p.N ^ ((2 : ℕ) : ℝ)
        ≤ Cbig * Real.log p.N ^ Cbig * envScale p R (j + 1) t * p.N ^ ((2 : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right k1 henv0)
            (Real.rpow_nonneg hNpos.le _)
      _ ≤ Cbig * Real.log p.N ^ Cbig * X * p.N ^ ((2 : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (henv (j + 1) (by omega)) (mul_nonneg hCbig0 hLC))
            (Real.rpow_nonneg hNpos.le _)
  have hcnΓ : Analysis.cnorm 2 (gamLayer Pr p R Nprev t) ≤ ENNReal.ofReal Bt := by
    rw [hΓfun]
    refine (Analysis.cnorm_finset_sum_le 2 (fun j x ↦
        Layer.Pres2.realTh R.X p.N (piece Pr p R Nprev (j + 1)) t x)
      p.M (fun j _ ↦ (hpiece_smooth (j + 1) (by omega)).of_le (by norm_cast))).trans ?_
    calc ∑ j ∈ Finset.range p.M,
          Analysis.cnorm 2 (Layer.Pres2.realTh R.X p.N (piece Pr p R Nprev (j + 1)) t)
        ≤ ∑ _ ∈ Finset.range p.M,
          ENNReal.ofReal (Cbig * Real.log p.N ^ Cbig * X * p.N ^ ((2 : ℕ) : ℝ)) :=
          Finset.sum_le_sum hcn_piece
      _ = ENNReal.ofReal ((p.M : ℝ) * (Cbig * Real.log p.N ^ Cbig * X * p.N ^ ((2 : ℕ) : ℝ))) := by
          norm_num
      _ ≤ ENNReal.ofReal Bt := ENNReal.ofReal_le_ofReal (by
          rw [hBt, hM]; exact mul_le_mul_of_nonneg_right (by linarith) hb1)
  have hdiffΓ : ∀ x, DifferentiableAt ℝ (gamLayer Pr p R Nprev t) x :=
    fun x ↦ (hΓs.differentiable (by simp)) x
  have hshift : ‖Layer.siteGrad (fun y ↦ gamLayer Pr p R Nprev t (d + y)) -
      Layer.siteGrad (gamLayer Pr p R Nprev t)‖ ≤
      8 * Bt * ‖d‖ := by
    have h1 := prop49_node_grad_ring_s_cyl_3_aux_siteGrad_disp _ d (hdiffΓ 0) (hdiffΓ d)
    have h2 := prop49_node_grad_ring_s_cyl_3_aux_gradLip hΓs hBt0 hcnΓ d
    nlinarith [norm_nonneg d]
  have habs : 8 * Bt * ‖d‖ ≤ p.N ^ (-(2 * p.β)) * (X * ‖R.xi p.N t‖) := by
    have hpoly := hN3 p.N hN3'
    rw [← hpβ] at hpoly
    have hN2r : p.N ^ ((2 : ℕ) : ℝ) * p.N ^ (-2 + 9 / 4 * p.β) = p.N ^ (9 / 4 * p.β) := by
      rw [← Real.rpow_add hNpos]; norm_num
    have step1 : 8 * Bt * ‖d‖ ≤ 8 * ((Mβ : ℝ) + 1) * Cbig * Real.log p.N ^ Cbig * X * p.N ^
        (9 / 4 * p.β) := by
      calc 8 * Bt * ‖d‖ ≤ 8 * Bt * p.N ^ (-2 + 9 / 4 * p.β) := mul_le_mul_of_nonneg_left hd
            (by positivity)
        _ = 8 * ((Mβ : ℝ) + 1) * Cbig * Real.log p.N ^ Cbig * X *
              (p.N ^ ((2 : ℕ) : ℝ) * p.N ^ (-2 + 9 / 4 * p.β)) := by rw [hBt]; ring
        _ = _ := by rw [hN2r]
    have hsq : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
    have hsq2 : Real.sqrt 2 * Real.sqrt 2⁻¹ = 1 := by norm_num
    have hNξ : p.N ≤ Real.sqrt 2 * ‖R.xi p.N t‖ := by
      have := mul_le_mul_of_nonneg_left hξ hsq.le
      calc p.N = Real.sqrt 2 * (Real.sqrt 2⁻¹ * p.N) := by rw [← mul_assoc, hsq2, one_mul]
        _ ≤ _ := this
    have e3 : p.N ^ (9 / 4 * p.β) = p.N ^ (9 / 4 * p.β - 1) * p.N := by
      nth_rewrite 3 [← Real.rpow_one p.N]; rw [← Real.rpow_add hNpos]; ring_nf
    have e4 : p.N ^ (9 / 4 * p.β - 1) * p.N ^ (1 - 17 * p.β / 4) = p.N ^ (-(2 * p.β)) := by
      rw [← Real.rpow_add hNpos]; ring_nf
    have hA' : Ash * Real.log p.N ^ Cbig * p.N ^ (9 / 4 * p.β - 1) ≤ p.N ^ (-(2 * p.β)) := by
      calc Ash * Real.log p.N ^ Cbig * p.N ^ (9 / 4 * p.β - 1)
          ≤ p.N ^ (1 - 17 * p.β / 4) * p.N ^ (9 / 4 * p.β - 1) :=
            mul_le_mul_of_nonneg_right hpoly (Real.rpow_nonneg hNpos.le _)
        _ = p.N ^ (-(2 * p.β)) := by rw [mul_comm, e4]
    calc 8 * Bt * ‖d‖ ≤ 8 * ((Mβ : ℝ) + 1) * Cbig * Real.log p.N ^ Cbig * X * p.N ^
          (9 / 4 * p.β) := step1
      _ = 8 * ((Mβ : ℝ) + 1) * Cbig * Real.log p.N ^ Cbig * X * p.N ^ (9 / 4 * p.β - 1) * p.N := by
          rw [e3]; ring
      _ ≤ 8 * ((Mβ : ℝ) + 1) * Cbig * Real.log p.N ^ Cbig * X * p.N ^ (9 / 4 * p.β - 1) *
            (Real.sqrt 2 * ‖R.xi p.N t‖) := by
          apply mul_le_mul_of_nonneg_left hNξ
          positivity
      _ = (Ash * Real.log p.N ^ Cbig * p.N ^ (9 / 4 * p.β - 1)) * (X * ‖R.xi p.N t‖) := by
          rw [hAsh]; ring
      _ ≤ p.N ^ (-(2 * p.β)) * (X * ‖R.xi p.N t‖) :=
          mul_le_mul_of_nonneg_right hA' (mul_nonneg hX0 (norm_nonneg _))
  have hXξ : 0 ≤ p.N ^ (-(2 * p.β)) * (X * ‖R.xi p.N t‖) := by positivity
  have k1 : C1 * Real.log p.N ^ C1 ≤ |C1| * Real.log p.N ^ |C1| :=
    BoussinesqBlowup.mul_rpow_le_mul_rpow_of_le (max_le (le_abs_self C1) (abs_nonneg C1)) hlog
  have k2 : (1 : ℝ) ≤ Real.log p.N ^ Cfin := Real.one_le_rpow hlog (by rw [hCfin]; positivity)
  have k3 : Real.log p.N ^ |C1| ≤ Real.log p.N ^ Cfin :=
    Real.rpow_le_rpow_of_exponent_le hlog (by rw [hCfin]; linarith)
  calc ‖Layer.siteGrad (fun y ↦ gamLayer Pr p R Nprev t (d + y)) +
        R.Theta (ramp Pr B Nprev) p.thetaSeed t • R.xi p.N t‖
      = ‖(Layer.siteGrad (gamLayer Pr p R Nprev t) +
        R.Theta (ramp Pr B Nprev) p.thetaSeed t • R.xi p.N t) +
          (Layer.siteGrad (fun y ↦ gamLayer Pr p R Nprev t (d + y)) -
            Layer.siteGrad (gamLayer Pr p R Nprev t))‖ := by
        congr 1; abel
    _ ≤ ‖Layer.siteGrad (gamLayer Pr p R Nprev t) +
        R.Theta (ramp Pr B Nprev) p.thetaSeed t • R.xi p.N t‖ +
          ‖Layer.siteGrad (fun y ↦ gamLayer Pr p R Nprev t (d + y)) -
            Layer.siteGrad (gamLayer Pr p R Nprev t)‖ :=
        norm_add_le _ _
    _ ≤ C1 * Real.log p.N ^ C1 * p.N ^ (-(2 * p.β)) * (X * ‖R.xi p.N t‖) +
          p.N ^ (-(2 * p.β)) * (X * ‖R.xi p.N t‖) := by linarith
    _ ≤ |C1| * Real.log p.N ^ Cfin * (p.N ^ (-(2 * p.β)) * (X * ‖R.xi p.N t‖)) +
          1 * Real.log p.N ^ Cfin * (p.N ^ (-(2 * p.β)) * (X * ‖R.xi p.N t‖)) := by
        refine add_le_add ?_ ?_
        · rw [mul_assoc (C1 * _)]
          exact mul_le_mul_of_nonneg_right
              (k1.trans (mul_le_mul_of_nonneg_left k3 (abs_nonneg _))) hXξ
        · rw [one_mul]; exact le_mul_of_one_le_left hXξ k2
    _ = Cfin * Real.log p.N ^ Cfin * p.N ^ (-(2 * p.β)) *
        (R.growth t * p.thetaSeed * ‖R.xi p.N t‖) := by
        rw [hCfin, hXdef]; ring

end EulerBlowup.Ring.Layer
