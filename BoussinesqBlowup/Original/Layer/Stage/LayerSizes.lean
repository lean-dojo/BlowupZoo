/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Original.Basic
import BoussinesqBlowup.Original.Layer.Iteration.ExactEquation
import Mathlib.Analysis.Real.Pi.Bounds

public import BoussinesqBlowup.Original.Layer.Stage.LayerSizes.Norms
import BoussinesqBlowup.Original.Lit.PotentialTheory

/-!
# The site gradient and the output of the layer

Shows that the velocity gradient of the layer at the site is `-Ω` times the shear of `ξ` up to a
small error (`norm_fderiv_uLayer_add_le`), and that at the half period point `xHalf` the gradient
of the layer is the one the reduced equation predicts up to a small error (`layer_at_xHalf`). It
defines the output `StageOutput` of one layer. The exact equation and the `C^k` norms of the layer
are in `BoussinesqBlowup.Layer.Stage.LayerSizes.Norms`.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff ENNReal NNReal
namespace BoussinesqBlowup
namespace Layer
variable {κ : ℝ} {M : ℕ} {B : Background}

/-- The velocity gradient of the layer at the site matches `-Ω` times the shear of `ξ` up to a
polylog factor times `N ^ (-2β)`. -/
theorem norm_fderiv_uLayer_add_le (Pr : Profiles) (β Cg : ℝ) :
    ∃ Nthr C : ℝ, 0 ≤ C ∧ ∀ (p : LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : Background} (R : RecipeKin κ p.M B) (K : S4Const) (Nprev : ℝ),
      GaugeHyp κ p B K Nprev Cg → S4Hyp R p K → AmpBound p R →
      ∀ t ∈ Icc B.tIn B.τ,
        ‖fderiv ℝ (uLayer Pr p R Nprev t) 0 +
            R.Omega p.N (ramp Pr B Nprev) p.thetaSeed t • shearCLM (R.xi p.N t)‖ ≤
          C * Real.log p.N ^ C * p.N ^ (-(2 * p.β)) *
            (B.nu κ p.N * (R.growth t * p.thetaSeed)) := by
  have hP := Lit.potential_theory_R2
  classical
  by_cases hβ : 0 < β ∧ β ≤ 1 / 80
  swap
  · exact ⟨0, 0, le_rfl, fun p hpβ _ ↦ absurd ⟨hpβ ▸ p.β_pos, hpβ ▸ p.β_le⟩ hβ⟩
  obtain ⟨hβ0, _⟩ := hβ
  obtain ⟨Nph, hphase⟩ := phaseHyp_of_gaugeHyp β Cg
  obtain ⟨Nenv, Cu, hCu0, henv⟩ := piece_om_envHyp Pr β Cg 5
  obtain ⟨N0, h0⟩ := piece_smooth Pr β Cg
  obtain ⟨Ns, hsmooth⟩ := uLayer_decay_smooth_aux Pr β Cg
  obtain ⟨N2, hcorr2⟩ := corrector_small Pr β Cg 2
  obtain ⟨Cm, hCm, em, hmain⟩ := exists_norm_fderiv_biotSavart_packet_sub_shear_le
  obtain ⟨Cc, hCc, ec, hmode⟩ := exists_norm_fderiv_biotSavart_packet_le
  set Mβ : ℕ := Nat.ceil (1 / β ^ 2) with hMβ
  set Kβ : ℝ := (Mβ + 1) * ((2 : ℝ) ^ Mβ + 1) * 2 * 2 with hKβ
  have hKβ0 : 0 ≤ Kβ := by positivity
  set Cχ1 : ℝ := ‖fderiv ℝ (biotSavart Pr.χc) 0‖ with hCχ1
  have hCχ10 : 0 ≤ Cχ1 := norm_nonneg _
  clear_value Kβ Cχ1
  set A1 : ℝ := 5 * Cm * 2 ^ em * Cu with hA1def
  set A2 : ℝ := 3 / 2 * Kβ * Cc * 2 ^ ec * 2 ^ Mβ * Cu with hA2def
  set ex1 : ℝ := Cu + ((em : ℝ) + 3) * |Cg| with he1def
  set ex2 : ℝ := Cu + (ec : ℝ) * |Cg| with he2def
  have hA10 : 0 ≤ A1 := by positivity
  have hA20 : 0 ≤ A2 := by positivity
  have he10 : 0 ≤ ex1 := by positivity
  have he20 : 0 ≤ ex2 := by positivity
  set C' : ℝ := A1 + A2 + Cχ1 + ex1 + ex2 + 1 with hC'
  have hC'0 : 0 ≤ C' := by positivity
  clear_value A1 A2 ex1 ex2
  refine ⟨max (max Nph Nenv) (max (max N0 Ns) N2), C', hC'0, ?_⟩
  intro p hpβ hpN κ B R K Nprev hG hH hA t ht
  simp only [max_le_iff] at hpN
  obtain ⟨⟨hNph, hNenv⟩, ⟨hN0, hNs⟩, hN2⟩ := hpN
  have hNpos : 0 < p.N := Real.exp_pos _
  have hN1 : 1 ≤ p.N := (Real.one_lt_exp_iff.2 one_pos).le.trans hG.N_ge
  have hlog : 1 ≤ Real.log p.N := hG.one_le_log_N
  have hlog0 : 0 ≤ Real.log p.N := zero_le_one.trans hlog
  have hM : p.M = Mβ := by rw [hMβ, LayerParams.M, hpβ]
  have hM1 : 1 ≤ p.M := by rw [hM, hMβ]; exact Nat.one_le_ceil_iff.2 (by positivity)
  have hph := hphase p hpβ hNph R K Nprev hG hH t ht
  have hodd : ∀ x, R.X t (-x) = -R.X t x := (hH.phaseHX t ht).odd
  have hX0 : R.X t 0 = 0 := by have h := hodd 0; rw [neg_zero] at h; linarith
  have hXs : ContDiff ℝ (⊤ : ℕ∞) (R.X t) := uLayer_decay_X_aux R t
  have hsm := h0 p hpβ hN0 R K Nprev hG hH
  obtain ⟨hsp, hball⟩ := layer_tsupport_subset_seedSupp Pr p R K Nprev hH t ht
  have hgauge : p.gauge Cg ≤ Real.log p.N ^ |Cg| := by
    unfold LayerParams.gauge; exact Real.rpow_le_rpow_of_exponent_le hlog (le_abs_self _)
  have hγ1 : 1 ≤ p.gammaStar := hph.one_le_γ
  have hγ : p.gammaStar ≤ Real.log p.N ^ |Cg| := hG.gammaStar.trans hgauge
  have hCX0 : 0 < K.CX := K.CX_pos
  have hCX : K.CX ≤ Real.log p.N ^ |Cg| := hG.CX.trans hgauge
  have hPC : p.gammaStar + K.CX ≤ 2 * Real.log p.N ^ |Cg| := by linarith only [hγ, hCX]
  have hPC1 : 1 ≤ p.gammaStar + K.CX := by linarith only [hγ1, hCX0]
  set GT : ℝ := R.growth t * p.thetaSeed with hGT
  have hGT0 : 0 ≤ GT := mul_nonneg (hA t ht).1 (Real.rpow_pos_of_pos hNpos _).le
  have hGTle : GT ≤ 2 * p.N ^ (-1 + p.β) := by rw [hGT]; exact (hA t ht).2
  have hnu : 0 ≤ B.nu κ p.N := B.nu_nonneg κ hNpos.le
  obtain ⟨hk0, -, hkinv⟩ := hG.kappa
  obtain ⟨hA1, -⟩ := hG.Aflat
  have hs0σ : Real.sqrt (κ / B.Aflat) ≤ B.sigma κ := by
    unfold Background.sigma
    refine Real.sqrt_le_sqrt ?_
    rw [div_le_iff₀ (by linarith only [hA1])]
    have h11 : (1 : ℝ) ≤ B.Aflat * B.Aflat := one_le_mul_of_one_le_of_one_le hA1 hA1
    calc κ = κ * 1 := by ring
      _ ≤ κ * (B.Aflat * B.Aflat) := mul_le_mul_of_nonneg_left h11 hk0.le
      _ = κ * B.Aflat * B.Aflat := by ring
  have hνGT : B.nu κ p.N * GT ≤ 2 * B.sigma κ * p.N ^ p.β := by
    have h1 : B.nu κ p.N * GT ≤ p.N * Real.sqrt (κ / B.Aflat) * (2 * p.N ^ (-1 + p.β)) :=
      mul_le_mul_of_nonneg_left hGTle hnu
    have h2 : p.N * p.N ^ (-1 + p.β) = p.N ^ p.β := by
      conv_lhs => rw [show p.N * p.N ^ (-1 + p.β) =
          p.N ^ (1 : ℝ) * p.N ^ (-1 + p.β) by rw [Real.rpow_one]]
      rw [← Real.rpow_add hNpos]; ring_nf
    calc B.nu κ p.N * GT ≤ p.N * Real.sqrt (κ / B.Aflat) * (2 * p.N ^ (-1 + p.β)) := h1
      _ = 2 * Real.sqrt (κ / B.Aflat) * (p.N * p.N ^ (-1 + p.β)) := by ring
      _ ≤ 2 * B.sigma κ * (p.N * p.N ^ (-1 + p.β)) :=
          mul_le_mul_of_nonneg_right (by linarith only [hs0σ])
            (by rw [h2]; exact Real.rpow_nonneg hNpos.le _)
      _ = 2 * B.sigma κ * p.N ^ p.β := by rw [h2]
  have hσ0 : 0 ≤ B.sigma κ := Real.sqrt_nonneg _
  clear_value GT
  obtain ⟨hΩs, -, -⟩ := hsmooth p hpβ hNs R K Nprev hG hH t ht
  have I2 : ∀ y, omegaPieces Pr p R Nprev t y =
      ∑ j ∈ Finset.range p.M, Pres2.realOm R.X p.N (piece Pr p R Nprev (j + 1)) t y := by
    intro y
    unfold omegaPieces
    rw [Finset.sum_range_succ']
    have hz : Pres2.realOm R.X p.N (piece Pr p R Nprev 0) t y = 0 := by
      simp [piece, pieceFam, Pres2.realOm, Pres2.zero, Analysis.Pres.zero]
    rw [hz, add_zero]
  have hgq : ∀ j, 1 ≤ j → ∀ (l : ℕ) (q : Fin 2),
      ContDiff ℝ (⊤ : ℕ∞) ((piece Pr p R Nprev j).om.g l q t) ∧
      tsupport ((piece Pr p R Nprev j).om.g l q t) ⊆ Metric.ball (0 : R2) (p.gammaStar * p.ell) :=
    fun j hj l q ↦ ⟨(hsm j hj t ht l q).2.1.1, ((hsp j hj l q).2.1).trans hball⟩
  have hpiece := fun j (hj : 1 ≤ j) ↦
    biotSavart_realOm_eq_sum R p.N (piece Pr p R Nprev j) t hXs (hgq j hj)
  have hpc : ∀ j ∈ Finset.range p.M,
      ContDiff ℝ (⊤ : ℕ∞) (Pres2.realOm R.X p.N (piece Pr p R Nprev (j + 1)) t) ∧
      HasCompactSupport (Pres2.realOm R.X p.N (piece Pr p R Nprev (j + 1)) t) :=
    fun j _ ↦ ⟨(hpiece (j + 1) (Nat.succ_pos j)).2.1, (hpiece (j + 1) (Nat.succ_pos j)).2.2.1⟩
  obtain ⟨-, hSc, hbs⟩ := biotSavart_finset_sum (Finset.range p.M)
    (fun j ↦ Pres2.realOm R.X p.N (piece Pr p R Nprev (j + 1)) t) hpc
  have e2 : omegaPieces Pr p R Nprev t =
      fun y ↦ ∑ j ∈ Finset.range p.M, Pres2.realOm R.X p.N (piece Pr p R Nprev (j + 1)) t y :=
        funext I2
  have hΩc : HasCompactSupport (omegaPieces Pr p R Nprev t) := by rw [e2]; exact hSc
  set BS : ℕ → ℕ × Fin 2 → R2 → R2 := fun j lq ↦
    biotSavart (packet p.N lq.1 (R.X t) (Analysis.slotPhase lq.2)
      ((piece Pr p R Nprev (j + 1)).om.g lq.1 lq.2 t)) with hBS
  set sj : ℕ → Finset (ℕ × Fin 2) := fun j ↦
    Finset.range ((piece Pr p R Nprev (j + 1)).om.L + 1) ×ˢ (Finset.univ : Finset (Fin 2)) with hsj
  have hUfun : uLayer Pr p R Nprev t = fun y ↦ (∑ j ∈ Finset.range p.M, ∑ lq ∈ sj j, BS j lq y) +
      corrCoeff Pr p R Nprev t • corrVel Pr y := by
    change biotSavart (fun y ↦
        omegaPieces Pr p R Nprev t y + corrCoeff Pr p R Nprev t * Pr.χc y) = _
    rw [biotSavart_add _ _ hΩs hΩc (contDiff_const.mul Pr.hχc.smooth)
        Pr.hχc.compact.mul_left, e2, hbs,
      biotSavart_const_mul Pr.hχc.smooth Pr.hχc.compact]
    funext y
    simp only [hBS, hsj]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [(hpiece (j + 1) (Nat.succ_pos j)).2.2.2]
  have hBSd : ∀ j lq, Differentiable ℝ (BS j lq) := fun j lq ↦ by
    simp only [hBS]
    obtain ⟨hc, hs⟩ := (hpiece (j + 1) (Nat.succ_pos j)).1 lq.1 lq.2
    exact (biotSavart_contDiff hP _ hc hs).differentiable (by simp)
  have hCVd : Differentiable ℝ (corrVel Pr) :=
    (biotSavart_contDiff hP _ Pr.hχc.smooth Pr.hχc.compact).differentiable (by simp)
  have hderiv : fderiv ℝ (uLayer Pr p R Nprev t) 0 =
      (∑ j ∈ Finset.range p.M, ∑ lq ∈ sj j, fderiv ℝ (BS j lq) 0) +
        corrCoeff Pr p R Nprev t • fderiv ℝ (corrVel Pr) 0 := by
    rw [hUfun]
    have h1 : HasFDerivAt (fun y ↦ ∑ j ∈ Finset.range p.M, ∑ lq ∈ sj j, BS j lq y)
        (∑ j ∈ Finset.range p.M, ∑ lq ∈ sj j, fderiv ℝ (BS j lq) 0) 0 :=
      HasFDerivAt.fun_sum fun j _ ↦ HasFDerivAt.fun_sum fun lq _ ↦ (hBSd j lq 0).hasFDerivAt
    have h2 := (hCVd 0).hasFDerivAt.const_smul (corrCoeff Pr p R Nprev t)
    exact (h1.add h2).fderiv
  have hLom : (piece Pr p R Nprev 1).om.L = 1 := by rfl
  set g10 : R2 → ℝ := (piece Pr p R Nprev 1).om.g 1 0 t with hg10
  have hg10_0 : g10 0 = -R.Omega p.N (ramp Pr B Nprev) p.thetaSeed t := by
    have h := (mainPiece_coef Pr p R Nprev t 0).2.1
    have hb : R.backLabel t B.tIn 0 = 0 := map_zero _
    rw [hg10, h, hb, smul_zero, Pr.hf.eq_one 0 (by simp)]
    simp only [RecipeKin.Omega]; ring
  have hgz : ∀ (l : ℕ) (q : Fin 2), (l, q) ≠ (1, (0 : Fin 2)) →
      (piece Pr p R Nprev 1).om.g l q t = fun _ ↦ 0 :=
    fun l q h ↦ funext fun y ↦ ((mainPiece_coef Pr p R Nprev t y).2.2 l q h).2
  have hE1 := henv p hpβ hNenv R K Nprev hG hH hA t ht 1 le_rfl hM1 1 le_rfl 0
  have hpdX0 : ∀ i : Fin 2, pd i (R.X t) 0 = R.xiN t i := by
    intro i
    have h := fderiv_poly_eval_zero_e (R.Xt t)
    fin_cases i
    · exact h.1
    · exact h.2
  have hgradV : gradV (R.X t) 0 = R.xiN t := by
    rw [eq_smul_e_add_smul_e (R.xiN t)]; unfold gradV; rw [hpdX0 0, hpdX0 1]
  have hxi : p.N • gradV (R.X t) 0 = R.xi p.N t := by rw [hgradV]; rfl
  have hsl0 : Analysis.slotPhase 0 = 0 := by simp [Analysis.slotPhase]
  have hmainb := hmain (R.X t) p.M p.gammaStar K.CX (p.gammaStar * p.ell) hph hX0 p.N
      hN1 g10 _ _ hE1
  rw [hxi, hgradV] at hmainb
  have hsum0 : ∑ lq ∈ sj 0, fderiv ℝ (BS 0 lq) 0 =
      fderiv ℝ (biotSavart (packet p.N 1 (R.X t) 0 g10)) 0 := by
    have hz : ∀ lq : ℕ × Fin 2, (lq.1, lq.2) ≠ (1, (0 : Fin 2)) → fderiv ℝ (BS 0 lq) 0 = 0 := by
      intro lq hne
      simp only [hBS, zero_add]
      rw [hgz lq.1 lq.2 hne, biotSavart_packet_zero]
      exact fderiv_const_apply _
    simp only [hsj, zero_add, hLom]
    rw [Finset.sum_product]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Fin.sum_univ_two, zero_add]
    rw [hz (0, 0) (by decide), hz (0, 1) (by decide), hz (1, 1) (by decide)]
    simp only [add_zero, zero_add, hBS, hsl0, hg10]
  set Tc : ℝ := 3 * Cc * (p.gammaStar + K.CX) ^ ec *
    (B.nu κ p.N * GT * 2 ^ Mβ * (Cu * Real.log p.N ^ Cu * p.N ^ (-(2 * p.β)))) with hTc
  have hTc0 : 0 ≤ Tc :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hCc) (pow_nonneg (by linarith only [hPC1]) _))
    (mul_nonneg (mul_nonneg (mul_nonneg hnu hGT0) (by positivity))
      (mul_nonneg (mul_nonneg hCu0 (Real.rpow_nonneg hlog0 _)) (Real.rpow_nonneg hNpos.le _)))
  clear_value Tc
  have hcorr_term : ∀ j ∈ Finset.range (p.M - 1), ∀ lq ∈ sj (j + 1),
      ‖fderiv ℝ (BS (j + 1) lq) 0‖ ≤ Tc := by
    intro j hj lq hlq
    have hj2 : j + 2 ≤ p.M := by have := Finset.mem_range.1 hj; omega
    have hpos : 1 ≤ j + 2 := by omega
    obtain ⟨-, hLb, -, -, -, hz0, -⟩ := piece_bands Pr p R Nprev (j + 2) hpos
    have hl : lq.1 ≤ 2 ^ Mβ := by
      have h1 : lq.1 < (piece Pr p R Nprev (j + 1 + 1)).om.L + 1 := by
        have := (Finset.mem_product.1 (by simpa only [hsj] using hlq)).1
        exact Finset.mem_range.1 this
      have h2 : (piece Pr p R Nprev (j + 2)).om.L ≤ 2 ^ Mβ :=
        hLb.trans (Nat.pow_le_pow_right (by norm_num) (by omega))
      have h3 : j + 1 + 1 = j + 2 := by omega
      rw [h3] at h1
      omega
    rcases Nat.eq_zero_or_pos lq.1 with hl0 | hlpos
    · have hzero : fderiv ℝ (BS (j + 1) lq) 0 = 0 := by
        simp only [hBS]
        have hge : (piece Pr p R Nprev (j + 1 + 1)).om.g lq.1 lq.2 t = fun _ ↦ 0 := by cas
        rw [hge, biotSavart_packet_zero]
        exact fderiv_const_apply _
      rw [hzero, norm_zero]; exact hTc0
    · have hE := henv p hpβ hNenv R K Nprev hG hH hA t ht (j + 2) hpos hj2 lq.1 hlpos lq.2
      have hb := hmode (R.X t) p.M p.gammaStar K.CX (p.gammaStar * p.ell) hph p.N hN1
          lq.1 hlpos _ _ _ hE
        (Analysis.slotPhase lq.2)
      have hBSeq : BS (j + 1) lq = biotSavart (packet p.N lq.1 (R.X t) (Analysis.slotPhase lq.2)
          ((piece Pr p R Nprev (j + 2)).om.g lq.1 lq.2 t)) := by rfl
      rw [hBSeq]
      refine hb.trans ?_
      have hNl : 0 < p.N * lq.1 := mul_pos hNpos (by exact_mod_cast hlpos)
      have hbr : (p.N * lq.1) ^ 1 / (p.N * lq.1) +
          (2 * p.N * lq.1) ^ 1 * (p.N ^ (2 * p.β) / (p.N * lq.1)) ^ (1 + 1) ≤ 3 := by
        rw [pow_one, div_self hNl.ne', pow_one]
        have hlam2 : (p.N ^ (2 * p.β)) ^ 2 ≤ p.N * lq.1 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]
          calc p.N ^ (2 * p.β * ((2 : ℕ) : ℝ)) ≤ p.N ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le hN1 (by push_cast; linarith only [p.β_le])
            _ = p.N := Real.rpow_one _
            _ ≤ p.N * lq.1 := le_mul_of_one_le_right hNpos.le (by exact_mod_cast hlpos)
        have hid : 2 * p.N * lq.1 * (p.N ^ (2 * p.β) / (p.N * lq.1)) ^ (1 + 1) =
            2 * ((p.N ^ (2 * p.β)) ^ 2 / (p.N * lq.1)) := by cas
        rw [hid]
        have h1 : (p.N ^ (2 * p.β)) ^ 2 / (p.N * lq.1) ≤ 1 := (div_le_one hNl).2 hlam2
        linarith only [h1]
      have hbr0 : 0 ≤ (p.N * lq.1) ^ 1 / (p.N * lq.1) +
          (2 * p.N * lq.1) ^ 1 * (p.N ^ (2 * p.β) / (p.N * lq.1)) ^ (1 + 1) := by positivity
      have hes0 : 0 ≤ envScale p R (j + 2) t := by
        unfold envScale; rw [← hGT]; exact mul_nonneg hGT0 (Real.rpow_nonneg hNpos.le _)
      have hes : envScale p R (j + 2) t ≤ GT * p.N ^ (-(2 * p.β)) := by
        unfold envScale; rw [← hGT]
        refine mul_le_mul_of_nonneg_left ?_ hGT0
        refine Real.rpow_le_rpow_of_exponent_le hN1 ?_
        have hj1 : (1 : ℝ) ≤ (((j + 2 : ℕ) : ℝ) - 1) := by
          push_cast; linarith only [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
        nlinarith only [hj1, p.β_pos]
      have hl' : (lq.1 : ℝ) ≤ 2 ^ Mβ := by exact_mod_cast hl
      have hCL0 : 0 ≤ Cu * Real.log p.N ^ Cu := mul_nonneg hCu0 (Real.rpow_nonneg hlog0 _)
      have hG0le : B.nu κ p.N * lq.1 * (Cu * Real.log p.N ^ Cu * envScale p R (j + 2) t) ≤
          B.nu κ p.N * 2 ^ Mβ * (Cu * Real.log p.N ^ Cu * (GT * p.N ^ (-(2 * p.β)))) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hl' hnu) (mul_le_mul_of_nonneg_left hes hCL0)
          (mul_nonneg hCL0 hes0) (mul_nonneg hnu (by positivity))
      have hCP0 : 0 ≤ Cc * (p.gammaStar + K.CX) ^ ec :=
        mul_nonneg hCc (pow_nonneg (by linarith only [hPC1]) _)
      calc Cc * (p.gammaStar + K.CX) ^ ec *
            (B.nu κ p.N * lq.1 * (Cu * Real.log p.N ^ Cu * envScale p R (j + 2) t)) *
            ((p.N * lq.1) ^ 1 / (p.N * lq.1) + (2 * p.N * lq.1) ^ 1 *
              (p.N ^ (2 * p.β) / (p.N * lq.1)) ^ (1 + 1))
          ≤ Cc * (p.gammaStar + K.CX) ^ ec *
            (B.nu κ p.N * 2 ^ Mβ * (Cu * Real.log p.N ^ Cu * (GT * p.N ^ (-(2 * p.β))))) * 3 :=
            mul_le_mul (mul_le_mul_of_nonneg_left hG0le hCP0) hbr hbr0
              (mul_nonneg hCP0 (mul_nonneg (mul_nonneg hnu (by positivity))
                (mul_nonneg hCL0 (mul_nonneg hGT0 (Real.rpow_nonneg hNpos.le _)))))
        _ = Tc := by rw [hTc]; ring
  have hcorr : ‖∑ j ∈ Finset.range (p.M - 1), ∑ lq ∈ sj (j + 1), fderiv ℝ (BS (j + 1) lq) 0‖ ≤
      Kβ / 2 * Tc := by
    refine (norm_sum_le _ _).trans ?_
    have hper : ∀ j ∈ Finset.range (p.M - 1),
        ‖∑ lq ∈ sj (j + 1), fderiv ℝ (BS (j + 1) lq) 0‖ ≤ ((2 : ℝ) ^ Mβ + 1) * 2 * Tc := by
      intro j hj
      have hj2 : j + 2 ≤ p.M := by have := Finset.mem_range.1 hj; omega
      refine (norm_sum_le _ _).trans ?_
      have hcard : ((sj (j + 1)).card : ℝ) ≤ (2 ^ Mβ + 1) * 2 := by
        obtain ⟨-, hLb, -⟩ := piece_bands Pr p R Nprev (j + 2) (by omega)
        simp only [hsj]
        rw [Finset.card_product, Finset.card_range, Finset.card_univ, Fintype.card_fin,
          show j + 1 + 1 = j + 2 by omega]
        have : (piece Pr p R Nprev (j + 2)).om.L + 1 ≤ 2 ^ Mβ + 1 := by
          have := hLb.trans (Nat.pow_le_pow_right (by norm_num) (by omega : j + 2 ≤ Mβ)); omega
        exact_mod_cast Nat.mul_le_mul_right 2 this
      calc ∑ lq ∈ sj (j + 1), ‖fderiv ℝ (BS (j + 1) lq) 0‖ ≤ ∑ _ ∈ sj (j + 1), Tc :=
            Finset.sum_le_sum (hcorr_term j hj)
        _ = (sj (j + 1)).card * Tc := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (2 ^ Mβ + 1) * 2 * Tc := mul_le_mul_of_nonneg_right hcard hTc0
    have hcount : ((Finset.range (p.M - 1)).card : ℝ) ≤ Mβ + 1 := by
      rw [Finset.card_range]
      have : p.M - 1 ≤ Mβ + 1 := by omega
      exact_mod_cast this
    calc ∑ j ∈ Finset.range (p.M - 1), ‖∑ lq ∈ sj (j + 1), fderiv ℝ (BS (j + 1) lq) 0‖
        ≤ ∑ j ∈ Finset.range (p.M - 1), ((2 : ℝ) ^ Mβ + 1) * 2 * Tc := Finset.sum_le_sum hper
      _ = (Finset.range (p.M - 1)).card * (((2 : ℝ) ^ Mβ + 1) * 2 * Tc) := by
        rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (Mβ + 1) * (((2 : ℝ) ^ Mβ + 1) * 2 * Tc) :=
        mul_le_mul_of_nonneg_right hcount (mul_nonneg (by positivity) hTc0)
      _ = Kβ / 2 * Tc := by rw [hKβ]; ring
  have hcχ : ‖corrCoeff Pr p R Nprev t • fderiv ℝ (corrVel Pr) 0‖ ≤
      B.nu κ p.N * GT * p.N ^ (-((2 : ℕ) : ℝ)) * Cχ1 := by
    rw [norm_smul, Real.norm_eq_abs]
    have hc := (hcorr2 p hpβ hN2 R K Nprev hG hH hA t ht).1
    rw [← hGT] at hc
    have hCV : ‖fderiv ℝ (corrVel Pr) 0‖ = Cχ1 := by rw [hCχ1]; rfl
    rw [hCV]
    exact mul_le_mul_of_nonneg_right hc hCχ10
  have hrange : Finset.range p.M = Finset.range (p.M - 1 + 1) := by rw [Nat.sub_add_cancel hM1]
  have hnegS : (-R.Omega p.N (ramp Pr B Nprev) p.thetaSeed t) • shearCLM (R.xi p.N t) =
      -(R.Omega p.N (ramp Pr B Nprev) p.thetaSeed t • shearCLM (R.xi p.N t)) := by
    ext v i; simp
  have hsplit : fderiv ℝ (uLayer Pr p R Nprev t) 0 + R.Omega p.N (ramp Pr B Nprev) p.thetaSeed t •
      shearCLM (R.xi p.N t)
      = (fderiv ℝ (biotSavart (packet p.N 1 (R.X t) 0 g10)) 0 - g10 0 • shearCLM (R.xi p.N t))
        + ∑ j ∈ Finset.range (p.M - 1), ∑ lq ∈ sj (j + 1), fderiv ℝ (BS (j + 1) lq) 0
        + corrCoeff Pr p R Nprev t • fderiv ℝ (corrVel Pr) 0 := by
    rw [hderiv, hrange, Finset.sum_range_succ', hsum0, hg10_0, hnegS]
    abel
  rw [hsplit]
  refine le_trans norm_add₃_le ?_
  have hes1 : envScale p R 1 t = GT := by unfold envScale; rw [← hGT]; simp
  simp only [Nat.cast_one, mul_one, hes1] at hmainb
  have hξγ : ‖R.xiN t‖ ≤ p.gammaStar := by
    have h := (hH.stretch t ht).2
    unfold LayerParams.gammaStar
    exact h.trans (div_le_div_of_nonneg_right (by norm_num) hG.psi0_pos.le)
  have hN4 : 0 ≤ p.N ^ (-(4 * p.β)) := Real.rpow_nonneg hNpos.le _
  have hγ3 : 1 ≤ p.gammaStar ^ 3 := one_le_pow₀ hγ1
  have hγ2 : 1 ≤ p.gammaStar ^ 2 := one_le_pow₀ hγ1
  have hA1 : (p.N ^ (2 * p.β)) ^ 2 / p.N ≤ p.N ^ (-(4 * p.β)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le, div_eq_mul_inv, ← Real.rpow_neg_one,
        ← Real.rpow_add hNpos]
    exact Real.rpow_le_rpow_of_exponent_le hN1 (by push_cast; linarith only [p.β_le])
  have hA2 : p.N ^ (2 * p.β) / p.N ≤ p.N ^ (-(4 * p.β)) := by
    rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hNpos]
    exact Real.rpow_le_rpow_of_exponent_le hN1 (by linarith only [p.β_le])
  have hA2' : p.N ^ (2 * p.β) / p.N ≤ 1 := by
    rw [div_le_one hNpos]
    conv_rhs => rw [← Real.rpow_one p.N]
    exact Real.rpow_le_rpow_of_exponent_le hN1 (by linarith only [p.β_le])
  have hA3 : (p.gammaStar * p.ell) ^ 2 = p.gammaStar ^ 2 * p.N ^ (-(4 * p.β)) := by
    unfold LayerParams.ell
    rw [mul_pow, ← Real.rpow_natCast (p.N ^ (-(2 * p.β))), ← Real.rpow_mul hNpos.le]; ring_nf
  have hB1 : (p.gammaStar * p.ell) ^ 2 + p.N ^ (2 * p.β) / p.N ≤
      2 * p.gammaStar ^ 2 * p.N ^ (-(4 * p.β)) := by
    rw [hA3]
    have := le_mul_of_one_le_left hN4 hγ2
    linarith only [this, hA2]
  have hB2 : (p.N ^ (2 * p.β) + p.N * ‖R.xiN t‖) / p.N ≤ 2 * p.gammaStar := by
    have hid : (p.N ^ (2 * p.β) + p.N * ‖R.xiN t‖) / p.N = p.N ^ (2 * p.β) / p.N + ‖R.xiN t‖ := by
      cas
    rw [hid]; linarith only [hA2', hξγ, hγ1]
  have hB20 : 0 ≤ (p.N ^ (2 * p.β) + p.N * ‖R.xiN t‖) / p.N := by positivity
  have hB3 : ((p.gammaStar * p.ell) ^ 2 + p.N ^ (2 * p.β) / p.N) *
      (p.N ^ (2 * p.β) + p.N * ‖R.xiN t‖) / p.N ≤
      2 * p.gammaStar ^ 2 * p.N ^ (-(4 * p.β)) * (2 * p.gammaStar) := by
    rw [mul_div_assoc]
    exact mul_le_mul hB1 hB2 hB20 (by positivity)
  have hA1' : (p.N ^ (2 * p.β)) ^ 2 / p.N ≤ p.gammaStar ^ 3 * p.N ^ (-(4 * p.β)) :=
    hA1.trans (le_mul_of_one_le_left hN4 hγ3)
  have hQ : (p.N ^ (2 * p.β)) ^ 2 / p.N +
      ((p.gammaStar * p.ell) ^ 2 + p.N ^ (2 * p.β) / p.N) *
        (p.N ^ (2 * p.β) + p.N * ‖R.xiN t‖) / p.N ≤
      5 * p.gammaStar ^ 3 * p.N ^ (-(4 * p.β)) := by linarith
  have hX0 : 0 ≤ B.nu κ p.N * GT := mul_nonneg hnu hGT0
  have hmain' : ‖fderiv ℝ (biotSavart (packet p.N 1 (R.X t) 0 g10)) 0 -
      g10 0 • shearCLM (R.xi p.N t)‖ ≤
      Cm * (p.gammaStar + K.CX) ^ em * (B.nu κ p.N * GT * (Cu * Real.log p.N ^ Cu)) *
        (5 * p.gammaStar ^ 3 * p.N ^ (-(4 * p.β))) := by
    refine hmainb.trans ?_
    have hid : B.nu κ p.N * (Cu * Real.log p.N ^ Cu * GT) =
        B.nu κ p.N * GT * (Cu * Real.log p.N ^ Cu) := by ring
    rw [hid]
    exact mul_le_mul_of_nonneg_left hQ
        (mul_nonneg (mul_nonneg hCm (pow_nonneg (by linarith only [hPC1]) _))
      (mul_nonneg hX0 (mul_nonneg hCu0 (Real.rpow_nonneg hlog0 _))))
  have hPCpow : ∀ n : ℕ, (p.gammaStar + K.CX) ^ n ≤ 2 ^ n * Real.log p.N ^ ((n : ℝ) * |Cg|) :=
    fun n ↦ by
    calc (p.gammaStar + K.CX) ^ n ≤ (2 * Real.log p.N ^ |Cg|) ^ n :=
          pow_le_pow_left₀ (by linarith only [hPC1]) hPC n
      _ = 2 ^ n * Real.log p.N ^ ((n : ℝ) * |Cg|) := by rw [mul_pow, rpow_pow_eq_rpow_nat_mul hlog]
  have hγ3le : p.gammaStar ^ 3 ≤ Real.log p.N ^ ((3 : ℝ) * |Cg|) := by
    calc p.gammaStar ^ 3 ≤ (Real.log p.N ^ |Cg|) ^ 3 := pow_le_pow_left₀
          (by linarith only [hγ1]) hγ 3
      _ = Real.log p.N ^ ((3 : ℝ) * |Cg|) := by rw [rpow_pow_eq_rpow_nat_mul hlog]; norm_num
  have hN42 : p.N ^ (-(4 * p.β)) ≤ p.N ^ (-(2 * p.β)) :=
    Real.rpow_le_rpow_of_exponent_le hN1 (by linarith only [p.β_pos])
  have hN22 : p.N ^ (-((2 : ℕ) : ℝ)) ≤ p.N ^ (-(2 * p.β)) :=
    Real.rpow_le_rpow_of_exponent_le hN1 (by push_cast; linarith only [p.β_le])
  have hNb0 : 0 ≤ p.N ^ (-(2 * p.β)) := Real.rpow_nonneg hNpos.le _
  have hLpow : ∀ a : ℝ, 0 ≤ Real.log p.N ^ a := fun a ↦ Real.rpow_nonneg hlog0 a
  have hm : ‖fderiv ℝ (biotSavart (packet p.N 1 (R.X t) 0 g10)) 0 - g10 0 • shearCLM (R.xi p.N t)‖ ≤
      A1 * Real.log p.N ^ ex1 * (B.nu κ p.N * GT) * p.N ^ (-(2 * p.β)) := by
    refine hmain'.trans ?_
    have h1 : Cm * (p.gammaStar + K.CX) ^ em ≤ Cm * (2 ^ em * Real.log p.N ^ ((em : ℝ) * |Cg|)) :=
      mul_le_mul_of_nonneg_left (hPCpow em) hCm
    have h2 : 5 * p.gammaStar ^ 3 * p.N ^ (-(4 * p.β)) ≤ 5 * Real.log p.N ^ ((3 : ℝ) * |Cg|) * p.N ^
        (-(2 * p.β)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hγ3le (by norm_num)) hN42 (Real.rpow_nonneg hNpos.le _)
        (by positivity)
    have hpow3 : Real.log p.N ^ ((em : ℝ) * |Cg|) * Real.log p.N ^ Cu * Real.log p.N ^
        ((3 : ℝ) * |Cg|) =
        Real.log p.N ^ ex1 := by
      rw [← Real.rpow_add (by linarith only [hlog]),
          ← Real.rpow_add (by linarith only [hlog]), he1def]; ring_nf
    calc Cm * (p.gammaStar + K.CX) ^ em * (B.nu κ p.N * GT * (Cu * Real.log p.N ^ Cu)) *
          (5 * p.gammaStar ^ 3 * p.N ^ (-(4 * p.β)))
        ≤ Cm * (2 ^ em * Real.log p.N ^ ((em : ℝ) * |Cg|)) *
          (B.nu κ p.N * GT * (Cu * Real.log p.N ^ Cu)) *
          (5 * Real.log p.N ^ ((3 : ℝ) * |Cg|) * p.N ^ (-(2 * p.β))) :=
          mul_le_mul (mul_le_mul_of_nonneg_right h1 (by positivity)) h2 (by positivity)
            (by positivity)
      _ = A1 * (Real.log p.N ^ ((em : ℝ) * |Cg|) * Real.log p.N ^ Cu *
          Real.log p.N ^ ((3 : ℝ) * |Cg|)) *
          (B.nu κ p.N * GT) * p.N ^ (-(2 * p.β)) := by rw [hA1def]; ring
      _ = A1 * Real.log p.N ^ ex1 * (B.nu κ p.N * GT) * p.N ^ (-(2 * p.β)) := by rw [hpow3]
  have hc : ‖∑ j ∈ Finset.range (p.M - 1), ∑ lq ∈ sj (j + 1), fderiv ℝ (BS (j + 1) lq) 0‖ ≤
      A2 * Real.log p.N ^ ex2 * (B.nu κ p.N * GT) * p.N ^ (-(2 * p.β)) := by
    refine hcorr.trans ?_
    rw [hTc]
    have h1 : Cc * (p.gammaStar + K.CX) ^ ec ≤ Cc * (2 ^ ec * Real.log p.N ^ ((ec : ℝ) * |Cg|)) :=
      mul_le_mul_of_nonneg_left (hPCpow ec) hCc
    have hpow2 : Real.log p.N ^ ((ec : ℝ) * |Cg|) * Real.log p.N ^ Cu = Real.log p.N ^ ex2 := by
      rw [← Real.rpow_add (by linarith only [hlog]), he2def]; ring_nf
    calc Kβ / 2 * (3 * Cc * (p.gammaStar + K.CX) ^ ec *
          (B.nu κ p.N * GT * 2 ^ Mβ * (Cu * Real.log p.N ^ Cu * p.N ^ (-(2 * p.β)))))
        = Kβ / 2 * 3 * (Cc * (p.gammaStar + K.CX) ^ ec) *
          (B.nu κ p.N * GT * 2 ^ Mβ * (Cu * Real.log p.N ^ Cu * p.N ^ (-(2 * p.β)))) := by ring
      _ ≤ Kβ / 2 * 3 * (Cc * (2 ^ ec * Real.log p.N ^ ((ec : ℝ) * |Cg|))) *
          (B.nu κ p.N * GT * 2 ^ Mβ * (Cu * Real.log p.N ^ Cu * p.N ^ (-(2 * p.β)))) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by positivity)) (by positivity)
      _ = A2 * (Real.log p.N ^ ((ec : ℝ) * |Cg|) * Real.log p.N ^ Cu) * (B.nu κ p.N * GT) * p.N ^
          (-(2 * p.β)) := by
          rw [hA2def]; ring
      _ = A2 * Real.log p.N ^ ex2 * (B.nu κ p.N * GT) * p.N ^ (-(2 * p.β)) := by rw [hpow2]
  have hr : ‖corrCoeff Pr p R Nprev t • fderiv ℝ (corrVel Pr) 0‖ ≤
      Cχ1 * (B.nu κ p.N * GT) * p.N ^ (-(2 * p.β)) := by
    refine hcχ.trans ?_
    calc B.nu κ p.N * GT * p.N ^ (-((2 : ℕ) : ℝ)) * Cχ1 =
          Cχ1 * (B.nu κ p.N * GT) * p.N ^ (-((2 : ℕ) : ℝ)) := by ring
      _ ≤ Cχ1 * (B.nu κ p.N * GT) * p.N ^ (-(2 * p.β)) :=
        mul_le_mul_of_nonneg_left hN22 (by positivity)
  have hL1e : Real.log p.N ^ ex1 ≤ Real.log p.N ^ C' :=
    Real.rpow_le_rpow_of_exponent_le hlog (by rw [hC']; linarith only [hA10, hA20, hCχ10, he20])
  have hL2e : Real.log p.N ^ ex2 ≤ Real.log p.N ^ C' :=
    Real.rpow_le_rpow_of_exponent_le hlog (by rw [hC']; linarith only [hA10, hA20, hCχ10, he10])
  have hL0e : (1 : ℝ) ≤ Real.log p.N ^ C' := Real.one_le_rpow hlog hC'0
  have hsumC : A1 + A2 + Cχ1 ≤ C' := by rw [hC']; linarith only [he10, he20]
  have hX0' : 0 ≤ B.nu κ p.N * GT * p.N ^ (-(2 * p.β)) := mul_nonneg hX0 hNb0
  calc ‖fderiv ℝ (biotSavart (packet p.N 1 (R.X t) 0 g10)) 0 - g10 0 • shearCLM (R.xi p.N t)‖ +
        ‖∑ j ∈ Finset.range (p.M - 1), ∑ lq ∈ sj (j + 1), fderiv ℝ (BS (j + 1) lq) 0‖ +
        ‖corrCoeff Pr p R Nprev t • fderiv ℝ (corrVel Pr) 0‖
      ≤ A1 * Real.log p.N ^ ex1 * (B.nu κ p.N * GT) * p.N ^ (-(2 * p.β)) +
        A2 * Real.log p.N ^ ex2 * (B.nu κ p.N * GT) * p.N ^ (-(2 * p.β)) +
        Cχ1 * (B.nu κ p.N * GT) * p.N ^ (-(2 * p.β)) := add_le_add (add_le_add hm hc) hr
    _ = (A1 * Real.log p.N ^ ex1 + A2 * Real.log p.N ^ ex2 + Cχ1 * 1) *
        (B.nu κ p.N * GT * p.N ^ (-(2 * p.β))) := by
        ring
    _ ≤ (A1 * Real.log p.N ^ C' + A2 * Real.log p.N ^ C' + Cχ1 * Real.log p.N ^ C') *
        (B.nu κ p.N * GT * p.N ^ (-(2 * p.β))) :=
        mul_le_mul_of_nonneg_right (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hL1e hA10)
          (mul_le_mul_of_nonneg_left hL2e hA20)) (mul_le_mul_of_nonneg_left hL0e hCχ10)) hX0'
    _ = (A1 + A2 + Cχ1) * Real.log p.N ^ C' * (B.nu κ p.N * GT * p.N ^ (-(2 * p.β))) := by ring
    _ ≤ C' * Real.log p.N ^ C' * (B.nu κ p.N * GT * p.N ^ (-(2 * p.β))) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsumC (hLpow _)) hX0'
    _ = C' * Real.log p.N ^ C' * p.N ^ (-(2 * p.β)) * (B.nu κ p.N * GT) := by ring

/-- The half period point `(π/|ξ|²) ξ` along the wave vector `ξ = N ξ_N` of the layer, where the
phase is close to `π`. -/
@[expose] def xHalf (p : LayerParams) (R : RecipeKin κ M B) (t : ℝ) : R2 :=
  (Real.pi / ‖R.xi p.N t‖ ^ 2) • R.xi p.N t

/-- The partial derivative of a mode `G y * sin (phase y)`, by the product and chain rules. -/
private theorem pd_mul_sin_phase (X : ℝ → R2 → ℝ) (N t : ℝ) (l : ℕ) (q : Fin 2) {G : R2 → ℝ}
    {x : R2} (hX : DifferentiableAt ℝ (X t) x) (hG : DifferentiableAt ℝ G x) (i : Fin 2) :
    pd i (fun y ↦ G y * Real.sin (Pres2.phase X N l q t y)) x =
      pd i G x * Real.sin (Pres2.phase X N l q t x) +
        G x * (Real.cos (Pres2.phase X N l q t x) * (N * l * pd i (X t) x)) := by
  have hph : HasFDerivAt (fun y ↦ Real.sin (Pres2.phase X N l q t y))
      (Real.cos (Pres2.phase X N l q t x) • ((N * l) • fderiv ℝ (X t) x)) x :=
    ((hX.hasFDerivAt.const_mul (N * l)).add_const (Analysis.slotPhase q)).sin
  unfold pd
  rw [(hG.hasFDerivAt.fun_mul hph).fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

/-- A smooth compactly supported mode `G y * sin (phase y)` is differentiable, and its `i`-th
partial derivative at `x` is at most `A * (K + N * L * D)` when `G` has `C^0` norm at most `A` and
`C^1` norm at most `A * K`, the `i`-th partial derivative of the phase is at most `D` at `x`, and
`l ≤ L`. -/
theorem mode_sin_pd_le (X : ℝ → R2 → ℝ) {N t A K D L : ℝ} {l : ℕ} (q : Fin 2) {G : R2 → ℝ} {x : R2}
    {i : Fin 2} (hX : Differentiable ℝ (X t)) (hGs : ContDiff ℝ ∞ G) (hGc : HasCompactSupport G)
    (hN : 0 ≤ N) (hG0 : Analysis.cn 0 G ≤ A) (hG1 : Analysis.cn 1 G ≤ A * K)
    (hdX : |pd i (X t) x| ≤ D)
    (hl : (l : ℝ) ≤ L) :
    Differentiable ℝ (fun y ↦ G y * Real.sin (Pres2.phase X N l q t y)) ∧
      |pd i (fun y ↦ G y * Real.sin (Pres2.phase X N l q t y)) x| ≤ A * (K + N * L * D) := by
  have hGd : Differentiable ℝ G := hGs.differentiable (by simp)
  refine ⟨hGd.mul (by unfold Pres2.phase; exact ((hX.const_mul _).add_const _).sin), ?_⟩
  have hk0 : ContDiff ℝ 0 G := hGs.of_le (by simp)
  have hk1 : ContDiff ℝ 1 G := hGs.of_le (by exact_mod_cast le_top)
  have hcn0 : |G x| ≤ A :=
    (Analysis.abs_iterPartial_le_cn (Analysis.cnorm_lt_top hk0 hGc).ne [] (by simp) x).trans hG0
  have hcn1 : |pd i G x| ≤ A * K :=
    (Analysis.abs_iterPartial_le_cn (Analysis.cnorm_lt_top hk1 hGc).ne [i] (by simp) x).trans hG1
  have hA : 0 ≤ A := (abs_nonneg _).trans hcn0
  have hNL : 0 ≤ N * L := mul_nonneg hN ((Nat.cast_nonneg l).trans hl)
  rw [pd_mul_sin_phase X N t l q (hX x) (hGd x) i]
  calc _ ≤ |pd i G x| * |Real.sin (Pres2.phase X N l q t x)| +
          |G x| * (|Real.cos (Pres2.phase X N l q t x)| * (N * l * |pd i (X t) x|)) := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg hN, Nat.abs_cast]
    _ ≤ A * K * 1 + A * (1 * (N * L * D)) :=
        add_le_add (mul_le_mul hcn1 (Real.abs_sin_le_one _) (abs_nonneg _)
          ((abs_nonneg _).trans hcn1))
          (mul_le_mul hcn0 (mul_le_mul (Real.abs_cos_le_one _)
            (mul_le_mul (mul_le_mul_of_nonneg_left hl hN) hdX (abs_nonneg _) hNL)
            (mul_nonneg (mul_nonneg hN (Nat.cast_nonneg l)) (abs_nonneg _)) zero_le_one)
            (mul_nonneg (abs_nonneg _)
              (mul_nonneg (mul_nonneg hN (Nat.cast_nonneg l)) (abs_nonneg _))) hA)
    _ = A * (K + N * L * D) := by ring

/-- The site gradient of a translate `y ↦ f(a + y)` is the gradient of `f` at `a`. -/
private theorem siteGrad_comp_add {f : R2 → ℝ} {a : R2} (hf : DifferentiableAt ℝ f a) :
    siteGrad (fun y ↦ f (a + y)) = (pd 0 f a) • e 0 + (pd 1 f a) • e 1 := by
  have h1 : HasFDerivAt f (fderiv ℝ f a) (a + 0) := by rw [add_zero]; exact hf.hasFDerivAt
  have h2 : HasFDerivAt (fun y : R2 ↦ a + y) (ContinuousLinearMap.id ℝ R2) 0 :=
    (hasFDerivAt_id (0 : R2)).const_add a
  have h : HasFDerivAt (fun y : R2 ↦ f (a + y))
      ((fderiv ℝ f a).comp (ContinuousLinearMap.id ℝ R2)) 0 :=
    h1.comp (0 : R2) h2
  simp only [siteGrad, pd, h.fderiv, ContinuousLinearMap.comp_id]

/-- Mean value bound: for `X(0) = 0` and `‖DX(y) - DX(0)‖ ≤ D` on a ball, `|X x - DX(0) x| ≤ D ‖x‖`
there. -/
private theorem abs_sub_fderiv_zero_apply_le {X : R2 → ℝ} (hX : Differentiable ℝ X)
    (hX0 : X 0 = 0) {r D : ℝ}
    (hdev : ∀ y ∈ Metric.ball (0 : R2) r, ‖fderiv ℝ X y - fderiv ℝ X 0‖ ≤ D)
    (x : R2) (hx : x ∈ Metric.ball (0 : R2) r) : |X x - fderiv ℝ X 0 x| ≤ D * ‖x‖ := by
  have h0 : (0 : R2) ∈ Metric.ball (0 : R2) r := Metric.mem_ball_self (Metric.pos_of_mem_ball hx)
  have key := Convex.norm_image_sub_le_of_norm_fderiv_le (f := fun y ↦ X y - fderiv ℝ X 0 y)
    (fun y _ ↦ (hX y).sub ((fderiv ℝ X 0).differentiableAt)) (fun y hy ↦ by
      rw [fderiv_fun_sub (hX y) (fderiv ℝ X 0).differentiableAt, ContinuousLinearMap.fderiv]
      exact hdev y hy) (convex_ball (0 : R2) r) h0 hx
  simpa [hX0, Real.norm_eq_abs] using key

/-- The derivative at the origin of a polynomial is the inner product with its linear part. -/
theorem fderiv_poly_eval_zero_apply {M : ℕ} (G : Analysis.Poly M) (v : R2) :
    fderiv ℝ (Analysis.Poly.eval G) 0 v = inner ℝ (Analysis.Poly.linVec G) v := by
  have h := fderiv_poly_eval_zero_e G
  conv_lhs => rw [eq_smul_e_add_smul_e v]
  rw [map_add, map_smul, map_smul, h.1, h.2]
  simp [EuclideanSpace.inner_eq_star_dotProduct, Fin.sum_univ_two, dotProduct]

/-- The ramp takes values in `[0, 1]`. -/
theorem ramp_mem_Icc (Pr : Profiles) (B : Background) (Nprev t : ℝ) :
    0 ≤ ramp Pr B Nprev t ∧ ramp Pr B Nprev t ≤ 1 := by
  have hw := Pr.hw
  have hmono : Monotone Pr.wb :=
    monotone_of_deriv_nonneg (hw.smooth.differentiable (by simp)) (fun s ↦ (hw.deriv_range s).1)
  unfold ramp
  constructor
  · rcases le_or_gt (Nprev * (t - B.tIn)) 0 with h | h
    · rw [hw.zero _ h]
    · have := hmono h.le; rwa [hw.zero 0 le_rfl] at this
  · rcases le_or_gt 1 (Nprev * (t - B.tIn)) with h | h
    · rw [hw.one _ h]
    · have := hmono h.le; rwa [hw.one 1 le_rfl] at this

/-- Under `S4Hyp`, `|whatD| ≤ CR' growth` on the stage. -/
private theorem abs_whatD_le_of_s4Hyp {κ : ℝ} {M : ℕ} {B : Background} (R : RecipeKin κ M B)
    (p : LayerParams)
    (K : S4Const) (hH : S4Hyp R p K) : ∀ t ∈ Icc B.tIn B.τ, |R.whatD t| ≤ K.CR' * R.growth t := by
  intro t ht
  have htIn : B.tIn ∈ Icc B.tIn B.τ := left_mem_Icc.2 hH.wf.tIn_lt.le
  have h := hH.propagator B.tIn htIn t ht ht.1
  have hG0 : R.growth B.tIn = 1 := by
    unfold RecipeKin.growth; rw [R.prop.init B.tIn htIn]; simp [e]
  rw [hG0, mul_one] at h
  calc |R.whatD t| = |(R.Rhat t B.tIn (e 0)) 1| := rfl
    _ ≤ ‖R.Rhat t B.tIn (e 0)‖ := abs_apply_le_norm _ _
    _ ≤ ‖R.Rhat t B.tIn‖ * ‖(e 0 : R2)‖ := ContinuousLinearMap.le_opNorm _ _
    _ = ‖R.Rhat t B.tIn‖ := by simp [e]
    _ ≤ K.CR' * R.growth t := h

/-- If `‖c Φ a‖ < 1/2`, the seed profile equals 1 at `c Φ a` and near `a`. -/
theorem seed_eq_one_near (Pr : Profiles) (c : ℝ) (Φ : R2 →L[ℝ] R2) (a : R2)
    (h : ‖c • Φ a‖ < 1 / 2) :
    Pr.f (c • Φ a) = 1 ∧ ∀ᶠ y in nhds a, Pr.f (c • Φ y) = 1 := by
  have hopen : IsOpen {y : R2 | ‖c • Φ y‖ < 1 / 2} :=
    isOpen_lt (continuous_norm.comp (Φ.continuous.const_smul c)) continuous_const
  exact ⟨Pr.hf.eq_one _ h.le,
    Filter.eventually_of_mem (hopen.mem_nhds h) fun y hy ↦ Pr.hf.eq_one _ (le_of_lt hy)⟩

/-- `|cos (ε + π) + 1| ≤ ε²/2`. -/
private theorem abs_cos_add_pi_add_one_le (ε : ℝ) : |Real.cos (ε + Real.pi) + 1| ≤ ε ^ 2 / 2 := by
  rw [Real.cos_add_pi]
  have h1 := Real.one_sub_sq_div_two_le_cos (x := ε)
  have h2 := Real.cos_le_one ε
  rw [abs_le]; constructor <;> linarith

/-- Partial derivatives of a finite sum of differentiable functions. -/
private theorem differentiable_sum_and_pd_sum {ι : Type*} (s : Finset ι) (F : ι → R2 → ℝ)
    (hF : ∀ i ∈ s, Differentiable ℝ (F i)) (x : R2) (i : Fin 2) :
    Differentiable ℝ (fun y ↦ ∑ k ∈ s, F k y) ∧ pd i (fun y ↦ ∑ k ∈ s, F k y) x = ∑ k ∈ s,
      pd i (F k) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact ⟨differentiable_const _, by simp [pd]⟩
  | insert a s ha ih =>
    obtain ⟨hd, hs⟩ := ih fun k hk ↦ hF k (Finset.mem_insert_of_mem hk)
    have hfa := hF a (Finset.mem_insert_self a s)
    simp only [Finset.sum_insert ha]
    refine ⟨hfa.add hd, ?_⟩
    rw [pd_add (hfa x) (hd x), hs]

/-- Finitely many reals indexed by `j < n` and a proof of `P j` have a common nonnegative upper
bound. -/
theorem exists_max_le_of_dite (n : ℕ) (P : ℕ → Prop) (f g : ∀ j, P j → ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ j (h : P j), j ∈ Finset.range n → max (f j h) 0 ≤ C ∧ max (g j h) 0 ≤ C := by
  classical
  have hterm0 : ∀ j, 0 ≤ (if h : P j then max (f j h) 0 + max (g j h) 0 else 0) := fun j ↦ by grind
  refine ⟨∑ j ∈ Finset.range n, (if h : P j then max (f j h) 0 + max (g j h) 0 else 0),
    Finset.sum_nonneg fun j _ ↦ hterm0 j, fun j h hj ↦ ?_⟩
  have := Finset.single_le_sum (f := fun j ↦ if h : P j then max (f j h) 0 + max (g j h) 0 else 0)
    (fun j _ ↦ hterm0 j) hj
  simp only [h, ↓reduceDIte] at this
  exact ⟨le_trans (le_add_of_nonneg_right (le_max_right _ _)) this,
    le_trans (le_add_of_nonneg_left (le_max_right _ _)) this⟩

/-- The half-period point `xt = (π / ‖N • ξ‖ ^ 2) • (N • ξ)` of a phase `X` with `X 0 = 0` and
gradient `ξ` at the origin, where `1 ≤ 2 * ‖ξ‖`, `1 ≤ γ` and `15 * γ ≤ N ^ (1 - 2 * β)`. A linear
map of norm at most `γ`, scaled by `N ^ (2 * β)`, sends `xt` into the ball of radius `1 / 2`. If the
gradient of `X` moves by at most `u ≤ 1 / 16` on the ball of radius `2 * γ * N ^ (-2 * β)`, then
`N * X xt` is `π` up to `7 * u`, and the gradient of `X` at `xt` is `ξ` up to `u` in each component
and at most `3 * ‖ξ‖`. -/
theorem halfPeriod_phase {X : R2 → ℝ} {ξ xt : R2} {Φ : R2 →L[ℝ] R2} {N β γ u : ℝ}
    (hxt : xt = (Real.pi / ‖N • ξ‖ ^ 2) • (N • ξ)) (hX : Differentiable ℝ X) (hX0 : X 0 = 0)
    (hgrad : ∀ v, fderiv ℝ X 0 v = inner ℝ ξ v) (hξ : 1 ≤ 2 * ‖ξ‖) (hN : 0 < N) (hγ1 : 1 ≤ γ)
    (hγN : 15 * γ ≤ N ^ (1 - 2 * β)) (hΦ : ‖Φ‖ ≤ γ) (hu1 : u ≤ 1 / 16)
    (hdev : ∀ y ∈ Metric.ball (0 : R2) (2 * (γ * N ^ (-(2 * β)))),
      ‖fderiv ℝ X y - fderiv ℝ X 0‖ ≤ u) :
    ‖(N ^ (-(2 * β)))⁻¹ • Φ xt‖ < 1 / 2 ∧ |N * X xt - Real.pi| ≤ 7 * u ∧
      ∀ i : Fin 2, |pd i X xt - ξ i| ≤ u ∧ |pd i X xt| ≤ 3 * ‖ξ‖ := by
  have hξpos : 0 < ‖ξ‖ := by linarith only [hξ]
  have hnorm : ‖N • ξ‖ = N * ‖ξ‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hN]
  have hx7 : ‖xt‖ ≤ 7 / N := by
    have hxnorm : ‖xt‖ = Real.pi / (N * ‖ξ‖) := by
      rw [hxt, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), hnorm]; field_simp
    rw [hxnorm, div_le_div_iff₀ (by positivity) hN]
    have hπ := Real.pi_lt_d2
    nlinarith only [hξ, hN, hπ]
  have h2βpos : 0 < N ^ (2 * β) := Real.rpow_pos_of_pos hN _
  have h15 : 15 ≤ N ^ (1 - 2 * β) := by linarith only [hγN, hγ1]
  have hcore : ‖(N ^ (-(2 * β)))⁻¹ • Φ xt‖ < 1 / 2 := by
    have h14 : 14 * γ * N ^ (2 * β) < N := by
      calc 14 * γ * N ^ (2 * β) < N ^ (1 - 2 * β) * N ^ (2 * β) :=
            mul_lt_mul_of_pos_right (by linarith only [hγN, hγ1]) h2βpos
        _ = N := by rw [← Real.rpow_add hN]; ring_nf; exact Real.rpow_one _
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 (Real.rpow_pos_of_pos hN _)),
      Real.rpow_neg hN.le, inv_inv]
    calc N ^ (2 * β) * ‖Φ xt‖ ≤ N ^ (2 * β) * (γ * (7 / N)) := by
          refine mul_le_mul_of_nonneg_left ((ContinuousLinearMap.le_opNorm _ _).trans ?_) h2βpos.le
          exact mul_le_mul hΦ hx7 (norm_nonneg _) (by linarith only [hγ1])
      _ = 7 * γ * N ^ (2 * β) / N := by ring
      _ < 1 / 2 := by rw [div_lt_iff₀ hN]; linarith only [h14]
  have hball : xt ∈ Metric.ball (0 : R2) (2 * (γ * N ^ (-(2 * β)))) := by
    rw [Metric.mem_ball, dist_zero_right]
    refine lt_of_le_of_lt hx7 ?_
    have hpow12 : N ^ (-(2 * β)) * N = N ^ (1 - 2 * β) := by
      rw [show (1 : ℝ) - 2 * β = -(2 * β) + 1 by ring, Real.rpow_add hN, Real.rpow_one]
    have h15' : (1 : ℝ) * 15 ≤ γ * N ^ (1 - 2 * β) :=
      mul_le_mul hγ1 h15 (by norm_num) (by linarith only [hγ1])
    rw [div_lt_iff₀ hN]
    calc (7 : ℝ) < 2 * (γ * N ^ (1 - 2 * β)) := by linarith only [h15']
      _ = 2 * (γ * N ^ (-(2 * β))) * N := by rw [← hpow12]; ring
  have hu0 : 0 ≤ u := (norm_nonneg _).trans (hdev xt hball)
  refine ⟨hcore, ?_, fun i ↦ ?_⟩
  · have hmvt := abs_sub_fderiv_zero_apply_le hX hX0 hdev xt hball
    have hxinner : inner ℝ ξ xt = Real.pi / N := by
      rw [hxt, inner_smul_right, hnorm, inner_smul_right, real_inner_self_eq_norm_sq]; field_simp
    rw [hgrad xt, hxinner] at hmvt
    rw [show N * X xt - Real.pi = N * (X xt - Real.pi / N) by field_simp, abs_mul, abs_of_pos hN]
    calc N * |X xt - Real.pi / N| ≤ N * (u * (7 / N)) :=
          mul_le_mul_of_nonneg_left (hmvt.trans (mul_le_mul_of_nonneg_left hx7 hu0)) hN.le
      _ = 7 * u := by field_simp
  have h1 : |pd i X xt - ξ i| ≤ u := by
    have hpd0 : pd i X 0 = ξ i := by
      change fderiv ℝ X 0 (e i) = ξ i
      rw [hgrad]
      fin_cases i <;> simp [e, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    rw [← hpd0]
    change |(fderiv ℝ X xt) (e i) - (fderiv ℝ X 0) (e i)| ≤ u
    rw [← sub_apply, ← Real.norm_eq_abs]
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    have he : ‖(e i : R2)‖ = 1 := by simp [e]
    rw [he, mul_one]
    exact hdev xt hball
  have h2 : |ξ i| ≤ ‖ξ‖ := abs_apply_le_norm _ _
  have h3 : |pd i X xt| ≤ |ξ i| + |pd i X xt - ξ i| := by grind
  exact ⟨h1, by linarith only [h1, h2, h3, hu1, hξ]⟩

/-- A piece whose temperature part is the single mode `g y * sin (phase y)` with `l = 1, q = 0`,
where `g` is differentiable and equal to the constant `-A` near `x`, and the phase at `x` is
`ε + π`, is differentiable with partial derivatives `A * cos ε * (N * ∂ᵢ X (x))` at `x`. -/
theorem realTh_single_mode_pd {X : ℝ → R2 → ℝ} {N t A ε : ℝ} {P : Pres2} {g : R2 → ℝ} {x : R2}
    (hX : Differentiable ℝ (X t)) (hL : P.th.L = 1) (hg10 : P.th.g 1 0 t = g)
    (hgz : ∀ (l : ℕ) (q : Fin 2), (l, q) ≠ (1, (0 : Fin 2)) → P.th.g l q t = fun _ ↦ 0)
    (hg : Differentiable ℝ g) (hgev : g =ᶠ[nhds x] fun _ ↦ -A)
    (hphase : Pres2.phase X N 1 0 t x = ε + Real.pi) :
    Differentiable ℝ (Pres2.realTh X N P t) ∧
      ∀ i : Fin 2, pd i (Pres2.realTh X N P t) x = A * Real.cos ε * (N * pd i (X t) x) := by
  have hreal : Pres2.realTh X N P t = fun y ↦ g y * Real.sin (Pres2.phase X N 1 0 t y) := by
    funext y
    unfold Pres2.realTh
    rw [hL]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Fin.sum_univ_two, zero_add]
    rw [hgz 0 0 (by decide), hgz 0 1 (by decide), hgz 1 1 (by decide), hg10]
    simp
  have hgd : fderiv ℝ g x = 0 := by rw [hgev.fderiv_eq]; simp
  rw [hreal]
  refine ⟨hg.mul (by unfold Pres2.phase; exact ((hX.const_mul _).add_const _).sin), fun i ↦ ?_⟩
  rw [pd_mul_sin_phase X N t 1 0 (hX x) (hg x) i, show pd i g x = 0 from by simp [pd, hgd],
    hgev.self_of_nhds, hphase, Real.cos_add_pi]
  push_cast; ring

/-- A sum over `j < n` of pieces `P j` with at most `2 ^ m` bands of modes, each mode differentiable
with partial derivatives at most `T` at `x`, is differentiable, and its two partial derivatives at
`x` add up in absolute value to at most `k * ((2 ^ m + 1) * 2 * 2 * T)` for any `k ≥ n`. -/
theorem realTh_sum_pd_le (X : ℝ → R2 → ℝ) (N t : ℝ) (P : ℕ → Pres2) {n m k : ℕ} (x : R2) {T : ℝ}
    (hT : 0 ≤ T) (hnk : n ≤ k) (hL : ∀ j < n, (P j).th.L ≤ 2 ^ m)
    (hmode : ∀ j < n, ∀ (l : ℕ) (q : Fin 2), l ≤ 2 ^ m → ∀ i : Fin 2,
      Differentiable ℝ (fun y ↦ (P j).th.g l q t y * Real.sin (Pres2.phase X N l q t y)) ∧
      |pd i (fun y ↦ (P j).th.g l q t y * Real.sin (Pres2.phase X N l q t y)) x| ≤ T) :
    Differentiable ℝ (fun y ↦ ∑ j ∈ Finset.range n, Pres2.realTh X N (P j) t y) ∧
      |pd 0 (fun y ↦ ∑ j ∈ Finset.range n, Pres2.realTh X N (P j) t y) x| +
        |pd 1 (fun y ↦ ∑ j ∈ Finset.range n, Pres2.realTh X N (P j) t y) x| ≤
          k * ((2 ^ m + 1) * 2 * 2 * T) := by
  have hFj : ∀ j ∈ Finset.range n, Differentiable ℝ (Pres2.realTh X N (P j) t) ∧
      |pd 0 (Pres2.realTh X N (P j) t) x| + |pd 1 (Pres2.realTh X N (P j) t) x| ≤
        (2 ^ m + 1) * 2 * 2 * T := by
    intro j hj
    have hj' := Finset.mem_range.1 hj
    set s : Finset (ℕ × Fin 2) := Finset.range ((P j).th.L + 1) ×ˢ Finset.univ with hs
    set mode : ℕ × Fin 2 → R2 → ℝ := fun lq y ↦
      (P j).th.g lq.1 lq.2 t y * Real.sin (Pres2.phase X N lq.1 lq.2 t y) with hmode_def
    have hFeq : Pres2.realTh X N (P j) t = fun y ↦ ∑ lq ∈ s, mode lq y := by
      funext y; simp only [Pres2.realTh, hs, Finset.sum_product, hmode_def]
    have hl_of : ∀ lq ∈ s, lq.1 ≤ 2 ^ m := fun lq hlq ↦ by grind
    have hcard : (s.card : ℝ) ≤ (2 ^ m + 1) * 2 := by
      rw [hs, Finset.card_product, Finset.card_range, Finset.card_univ, Fintype.card_fin]
      have : (P j).th.L + 1 ≤ 2 ^ m + 1 := by have := hL j hj'; omega
      exact_mod_cast Nat.mul_le_mul_right 2 this
    have hmodes : ∀ lq ∈ s, Differentiable ℝ (mode lq) := fun lq hlq ↦
      (hmode j hj' lq.1 lq.2 (hl_of lq hlq) 0).1
    clear_value s mode
    obtain ⟨hdiff, hsg0⟩ := differentiable_sum_and_pd_sum s mode hmodes x 0
    obtain ⟨-, hsg1⟩ := differentiable_sum_and_pd_sum s mode hmodes x 1
    rw [hFeq]
    refine ⟨hdiff, ?_⟩
    rw [hsg0, hsg1]
    have hb : ∀ i : Fin 2, |∑ lq ∈ s, pd i (mode lq) x| ≤ s.card * T := fun i ↦ by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ lq ∈ s, |pd i (mode lq) x| ≤ ∑ _ ∈ s, T := Finset.sum_le_sum fun lq hlq ↦ by
              have := (hmode j hj' lq.1 lq.2 (hl_of lq hlq) i).2
              simp only [hmode_def] at this ⊢
              exact this
        _ = s.card * T := by rw [Finset.sum_const, nsmul_eq_mul]
    calc |∑ lq ∈ s, pd 0 (mode lq) x| + |∑ lq ∈ s, pd 1 (mode lq) x| ≤ s.card * T + s.card * T :=
          add_le_add (hb 0) (hb 1)
      _ = s.card * (2 * T) := by ring
      _ ≤ (2 ^ m + 1) * 2 * (2 * T) := mul_le_mul_of_nonneg_right hcard (by linarith only [hT])
      _ = (2 ^ m + 1) * 2 * 2 * T := by ring
  obtain ⟨hdS, hS0⟩ := differentiable_sum_and_pd_sum (Finset.range n) (fun j ↦
      Pres2.realTh X N (P j) t)
    (fun j hj ↦ (hFj j hj).1) x 0
  obtain ⟨-, hS1⟩ := differentiable_sum_and_pd_sum (Finset.range n)
    (fun j ↦ Pres2.realTh X N (P j) t) (fun j hj ↦ (hFj j hj).1) x 1
  refine ⟨hdS, ?_⟩
  rw [hS0, hS1]
  refine (add_le_add (Finset.abs_sum_le_sum_abs _ _) (Finset.abs_sum_le_sum_abs _ _)).trans ?_
  rw [← Finset.sum_add_distrib]
  have hcount : ((Finset.range n).card : ℝ) ≤ k := by rw [Finset.card_range]; exact_mod_cast hnk
  calc ∑ j ∈ Finset.range n, (|pd 0 (Pres2.realTh X N (P j) t) x| +
      |pd 1 (Pres2.realTh X N (P j) t) x|)
      ≤ ∑ j ∈ Finset.range n, ((2 : ℝ) ^ m + 1) * 2 * 2 * T :=
        Finset.sum_le_sum fun j hj ↦ (hFj j hj).2
    _ = (Finset.range n).card * (((2 : ℝ) ^ m + 1) * 2 * 2 * T) := by
      rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ k * (((2 : ℝ) ^ m + 1) * 2 * 2 * T) := mul_le_mul_of_nonneg_right hcount (by positivity)

/-- A sum over `j < n` of pieces `P j` with at most `2 ^ m` bands of vorticity modes, each
coefficient at most `T` in absolute value at `x`, is at most `k * ((2 ^ m + 1) * 2 * T)` at `x` for
any `k ≥ n`. -/
theorem abs_realOm_sum_le (X : ℝ → R2 → ℝ) (N t : ℝ) (P : ℕ → Pres2) {n m k : ℕ} (x : R2) {T : ℝ}
    (hT : 0 ≤ T) (hnk : n ≤ k) (hL : ∀ j < n, (P j).om.L ≤ 2 ^ m)
    (hmode : ∀ j < n, ∀ (l : ℕ) (q : Fin 2), l ≤ 2 ^ m → |(P j).om.g l q t x| ≤ T) :
    |∑ j ∈ Finset.range n, Pres2.realOm X N (P j) t x| ≤ k * ((2 ^ m + 1) * 2 * T) := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hper : ∀ j ∈ Finset.range n, |Pres2.realOm X N (P j) t x| ≤ ((2 : ℝ) ^ m + 1) * 2 * T := by
    intro j hj
    have hj' := Finset.mem_range.1 hj
    unfold Pres2.realOm
    rw [← Finset.sum_product']
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hcard : (((Finset.range ((P j).om.L + 1)) ×ˢ (Finset.univ : Finset (Fin 2))).card : ℝ)
        ≤ (2 ^ m + 1) * 2 := by
      rw [Finset.card_product, Finset.card_range, Finset.card_univ, Fintype.card_fin]
      have : (P j).om.L + 1 ≤ 2 ^ m + 1 := by have := hL j hj'; omega
      exact_mod_cast Nat.mul_le_mul_right 2 this
    calc ∑ lq ∈ (Finset.range ((P j).om.L + 1)) ×ˢ (Finset.univ : Finset (Fin 2)),
          |(P j).om.g lq.1 lq.2 t x * Real.cos (Pres2.phase X N lq.1 lq.2 t x)|
        ≤ ∑ _ ∈ (Finset.range ((P j).om.L + 1)) ×ˢ (Finset.univ : Finset (Fin 2)), T :=
          Finset.sum_le_sum fun lq hlq ↦ by
            rw [abs_mul]
            refine (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)).trans
              (hmode j hj' lq.1 lq.2 ?_)
            have := Finset.mem_range.1 (Finset.mem_product.1 hlq).1; have := hL j hj'; omega
      _ = (((Finset.range ((P j).om.L + 1)) ×ˢ (Finset.univ : Finset (Fin 2))).card : ℝ) * T := by
          norm_num
      _ ≤ (2 ^ m + 1) * 2 * T := mul_le_mul_of_nonneg_right hcard hT
  have hcount : ((Finset.range n).card : ℝ) ≤ k := by rw [Finset.card_range]; exact_mod_cast hnk
  calc ∑ j ∈ Finset.range n, |Pres2.realOm X N (P j) t x|
      ≤ ∑ j ∈ Finset.range n, ((2 : ℝ) ^ m + 1) * 2 * T := Finset.sum_le_sum hper
    _ = (Finset.range n).card * (((2 : ℝ) ^ m + 1) * 2 * T) := by
      rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ k * (((2 : ℝ) ^ m + 1) * 2 * T) := mul_le_mul_of_nonneg_right hcount (by positivity)

/-- The site gradient at the half-period point `xt` of a layer `θ = m + S`. If the main mode `m` has
partial derivatives `A * cos ε * (N * ∂ᵢ X (xt))` with `∂ᵢ X (xt)` within `u` of `ξᵢ`,
`|ε| ≤ 7 * u`, `16 * u ≤ N ^ (-β)`, and the gradient of the tail `S` is at most half of
`N ^ (-β) * (G * (N * ‖ξ‖))`, then the site gradient of `θ` at `xt` is within
`N ^ (-β) * (G * (N * ‖ξ‖))` of `A • (N • ξ)`. -/
theorem siteGrad_half_sub_le {θ m S X : R2 → ℝ} {ξ xt : R2} {N β A G u ε : ℝ}
    (hθ : θ = fun y ↦ m y + S y) (hm : DifferentiableAt ℝ m xt) (hS : DifferentiableAt ℝ S xt)
    (hpdm : ∀ i : Fin 2, pd i m xt = A * Real.cos ε * (N * pd i X xt))
    (hdX : ∀ i : Fin 2, |pd i X xt - ξ i| ≤ u) (hA0 : 0 ≤ A) (hAG : A ≤ G) (hN : 0 < N)
    (hξ : 1 ≤ 2 * ‖ξ‖) (hε : |ε| ≤ 7 * u) (hε1 : |ε| ≤ 1 / 2) (hu16 : 16 * u ≤ N ^ (-β))
    (htail : |pd 0 S xt| + |pd 1 S xt| ≤ N ^ (-β) * (G * (N * ‖ξ‖)) / 2) :
    ‖siteGrad (fun y ↦ θ (xt + y)) - A • (N • ξ)‖ ≤ N ^ (-β) * (G * (N * ‖ξ‖)) := by
  have hG0 : 0 ≤ G := hA0.trans hAG
  have hNβ0 : 0 ≤ N ^ (-β) := Real.rpow_nonneg hN.le _
  have hξ0 : 0 ≤ ‖ξ‖ := norm_nonneg _
  have hθd : DifferentiableAt ℝ θ xt := by rw [hθ]; exact hm.add hS
  rw [siteGrad_comp_add hθd]
  have hvec : (pd 0 θ xt) • e 0 + (pd 1 θ xt) • e 1 - A • (N • ξ)
      = (pd 0 θ xt - A * (N * ξ 0)) • e 0 + (pd 1 θ xt - A * (N * ξ 1)) • e 1 := by
    conv_lhs => rw [eq_smul_e_add_smul_e ξ]
    simp only [smul_add, smul_smul, sub_smul]
    abel
  rw [hvec]
  refine (norm_smul_e_add_smul_e_le _ _).trans ?_
  have hc1 : |Real.cos ε - 1| ≤ ε ^ 2 / 2 := by
    have := abs_cos_add_pi_add_one_le ε
    rwa [Real.cos_add_pi, show -Real.cos ε + 1 = -(Real.cos ε - 1) by ring, abs_neg] at this
  have hcomp : ∀ i : Fin 2, |pd i θ xt - A * (N * ξ i)| ≤
      G * N * u + G * N * (ε ^ 2 / 2) * ‖ξ‖ + |pd i S xt| := by
    intro i
    rw [hθ, pd_add hm hS, hpdm i]
    have hsplit : A * Real.cos ε * (N * pd i X xt) + pd i S xt - A * (N * ξ i)
        = A * N * Real.cos ε * (pd i X xt - ξ i) + A * N * (Real.cos ε - 1) * ξ i +
          pd i S xt := by ring
    rw [hsplit]
    refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ?_ ?_)) le_rfl)
    · rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hA0, abs_of_pos hN]
      calc A * N * |Real.cos ε| * |pd i X xt - ξ i| ≤ G * N * 1 * u :=
            mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_right hAG hN.le) (Real.abs_cos_le_one _)
              (abs_nonneg _) (mul_nonneg hG0 hN.le)) (hdX i) (abs_nonneg _)
              (mul_nonneg (mul_nonneg hG0 hN.le) zero_le_one)
        _ = G * N * u := by ring
    · rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hA0, abs_of_pos hN]
      exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_right hAG hN.le) hc1 (abs_nonneg _)
        (mul_nonneg hG0 hN.le)) (abs_apply_le_norm _ _) (abs_nonneg _)
        (mul_nonneg (mul_nonneg hG0 hN.le) (by positivity))
  have hε2 : ε ^ 2 ≤ N ^ (-β) / 4 := by
    have h' : ε ^ 2 ≤ |ε| * (1 / 2) := by
      rw [← sq_abs]; nlinarith only [abs_nonneg ε, hε1]
    nlinarith only [h', hε, hu16, abs_nonneg ε]
  have hT1 : 2 * (G * N * u) ≤ N ^ (-β) * (G * (N * ‖ξ‖)) / 4 := by
    have h2u : 2 * u ≤ N ^ (-β) * ‖ξ‖ / 4 := by nlinarith
    have := mul_le_mul_of_nonneg_left h2u (mul_nonneg hG0 hN.le)
    linarith only [this, show 2 * (G * N * u) = G * N * (2 * u) by ring,
      show G * N * (N ^ (-β) * ‖ξ‖ / 4) = N ^ (-β) * (G * (N * ‖ξ‖)) / 4 by ring]
  have hT2 : 2 * (G * N * (ε ^ 2 / 2) * ‖ξ‖) ≤ N ^ (-β) * (G * (N * ‖ξ‖)) / 4 := by
    have := mul_le_mul_of_nonneg_left hε2 (mul_nonneg (mul_nonneg hG0 hN.le) hξ0)
    linarith only [this, show 2 * (G * N * (ε ^ 2 / 2) * ‖ξ‖) = G * N * ‖ξ‖ * ε ^ 2 by ring,
      show G * N * ‖ξ‖ * (N ^ (-β) / 4) = N ^ (-β) * (G * (N * ‖ξ‖)) / 4 by ring]
  have hc0 := hcomp 0
  have hc1' := hcomp 1
  linarith only [hc0, hc1', hT1, hT2, htail]

/-- The main vorticity mode at the half-period point: for `ν, s, G ≥ 0` and `0 ≤ w ≤ 1`, if the
phase there is `ε + π` with `|ε| ≤ 7 * u`, `16 * u ≤ N ^ (-β)` and `5 * (C * u) ≤ 1`, and
`|W| ≤ C * G`, then `-(w * (ν * (s * W))) * cos (ε + π)` is within `N ^ (-β) * (ν * (G * s)) / 3`
of `ν * (w * s * W)`. -/
theorem abs_mainOmega_half_sub_le {ν w s W G C u ε N β : ℝ} (hν : 0 ≤ ν) (hw0 : 0 ≤ w) (hw1 : w ≤ 1)
    (hs : 0 ≤ s) (hG : 0 ≤ G) (hW : |W| ≤ C * G) (hε : |ε| ≤ 7 * u)
    (hu16 : 16 * u ≤ N ^ (-β)) (h5u : 5 * (C * u) ≤ 1) :
    |-(w * (ν * (s * W))) * Real.cos (ε + Real.pi) - ν * (w * s * W)| ≤
      N ^ (-β) * (ν * (G * s)) / 3 := by
  have hu0 : 0 ≤ u := by linarith [abs_nonneg ε]
  -- For `C < 0` the bound on `W` forces `W = 0`, and both sides are trivial.
  rcases lt_or_ge C 0 with hC | hC
  · have hW0 : W = 0 :=
      abs_eq_zero.mp (le_antisymm (hW.trans (mul_nonpos_of_nonpos_of_nonneg hC.le hG))
        (abs_nonneg W))
    have hN : 0 ≤ N ^ (-β) := by linarith
    subst hW0
    simp only [mul_zero, neg_zero, zero_mul, sub_zero, abs_zero]
    exact div_nonneg (mul_nonneg hN (mul_nonneg hν (mul_nonneg hG hs))) (by norm_num)
  have hrw : -(w * (ν * (s * W))) * Real.cos (ε + Real.pi) - ν * (w * s * W)
      = -(ν * w * s * W) * (Real.cos (ε + Real.pi) + 1) := by ring
  rw [hrw, abs_mul, abs_neg]
  have h1 : |ν * w * s * W| ≤ ν * s * (C * G) := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hν, abs_of_nonneg hw0, abs_of_nonneg hs]
    calc ν * w * s * |W| ≤ ν * 1 * s * (C * G) :=
          mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw1 hν) hs) hW
            (abs_nonneg _) (mul_nonneg (mul_nonneg hν zero_le_one) hs)
      _ = ν * s * (C * G) := by ring
  have hε2u : ε ^ 2 ≤ 49 * u ^ 2 := by
    rw [← sq_abs]; nlinarith only [hε, abs_nonneg ε, hu0]
  have hbound : C * G * (ε ^ 2 / 2) ≤ G * (N ^ (-β) / 3) := by
    have hc : C * (ε ^ 2 / 2) ≤ N ^ (-β) / 3 := by nlinarith only [hε2u, h5u, hu16, hu0, hC]
    nlinarith only [hc, hG]
  calc |ν * w * s * W| * |Real.cos (ε + Real.pi) + 1|
      ≤ (ν * s * (C * G)) * (ε ^ 2 / 2) :=
        mul_le_mul h1 (abs_cos_add_pi_add_one_le ε) (abs_nonneg _) (mul_nonneg (mul_nonneg hν hs)
          (mul_nonneg hC hG))
    _ = ν * s * (C * G * (ε ^ 2 / 2)) := by ring
    _ ≤ ν * s * (G * (N ^ (-β) / 3)) := mul_le_mul_of_nonneg_left hbound (mul_nonneg hν hs)
    _ = N ^ (-β) * (ν * (G * s)) / 3 := by ring

/-- A corrector term `c * χ x` with `|c| ≤ ν * G * N ^ (-2)` and a smooth compactly supported bump
`χ` with `3 * ‖χ‖_{C^0} ≤ N` is at most `N ^ (-β) * (ν * G) / 3` when `1 ≤ N` and `β ≤ 1`. -/
theorem abs_mul_bump_le {χ : R2 → ℝ} (hχs : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    {c N β ν G : ℝ}
    (x : R2) (hN1 : 1 ≤ N) (hβ : β ≤ 1) (hν : 0 ≤ ν) (hG : 0 ≤ G) (hχN : 3 * Analysis.cn 0 χ ≤ N)
    (hc : |c| ≤ ν * G * N ^ (-((2 : ℕ) : ℝ))) :
    |c * χ x| ≤ N ^ (-β) * (ν * G) / 3 := by
  have hNpos : 0 < N := by linarith only [hN1]
  have hχ : |χ x| ≤ Analysis.cn 0 χ :=
    Analysis.abs_iterPartial_le_cn
      (Analysis.cnorm_lt_top (hχs.of_le (by simp)) hχc).ne [] (by simp) x
  have h3 : 0 ≤ N ^ (-((2 : ℕ) : ℝ)) := Real.rpow_nonneg hNpos.le _
  have hN2le : N ^ (-((2 : ℕ) : ℝ)) * Analysis.cn 0 χ ≤ N ^ (-β) / 3 := by
    have h1 : N ≤ N ^ (2 - β) := by
      conv_lhs => rw [← Real.rpow_one N]
      exact Real.rpow_le_rpow_of_exponent_le hN1 (by linarith only [hβ])
    have h2 : N ^ (-((2 : ℕ) : ℝ)) * N ^ (2 - β) = N ^ (-β) := by
      rw [← Real.rpow_add hNpos]; norm_num; ring_nf
    calc N ^ (-((2 : ℕ) : ℝ)) * Analysis.cn 0 χ ≤ N ^ (-((2 : ℕ) : ℝ)) * (N ^ (2 - β) / 3) := by cas
      _ = N ^ (-β) / 3 := by rw [← h2]; ring
  rw [abs_mul]
  calc |c| * |χ x| ≤ (ν * G * N ^ (-((2 : ℕ) : ℝ))) * Analysis.cn 0 χ :=
        mul_le_mul hc hχ (abs_nonneg _) (mul_nonneg (mul_nonneg hν hG) h3)
    _ = ν * G * (N ^ (-((2 : ℕ) : ℝ)) * Analysis.cn 0 χ) := by ring
    _ ≤ ν * G * (N ^ (-β) / 3) := mul_le_mul_of_nonneg_left hN2le (mul_nonneg hν hG)
    _ = N ^ (-β) * (ν * G) / 3 := by ring

/-- The polylogarithmic absorption of the tail of the layer gradient at the half-period point: if
`2 * K * C * (2 + 3 * 2 ^ m) * L ≤ N ^ β` and `1 ≤ 2 * ξ * N ^ (1 - 2 * β)`, then `K` times the mode
bound `C * L * (G * N ^ (-2 * β)) * (N ^ (2 * β) + N * 2 ^ m * (3 * ξ))` is at most
`N ^ (-β) * (G * (N * ξ)) / 2`. -/
theorem halfPeriod_tail_absorb {N β K C L G ξ : ℝ} {m : ℕ} (hN : 0 < N) (hK : 0 ≤ K)
    (hCLG : 0 ≤ C * L * G)
    (hG : 0 ≤ G) (hξ : 0 ≤ ξ) (hone : 1 ≤ 2 * ξ * N ^ (1 - 2 * β))
    (habs : 2 * K * C * (2 + 3 * 2 ^ m) * L ≤ N ^ β) :
    K * (C * L * (G * N ^ (-(2 * β))) * (N ^ (2 * β) + N * 2 ^ m * (3 * ξ))) ≤
      N ^ (-β) * (G * (N * ξ)) / 2 := by
  have hNN : N ^ (-(2 * β)) * N ^ (2 * β) = 1 := by rw [← Real.rpow_add hN]; simp
  have hpow12 : N ^ (-(2 * β)) * N = N ^ (1 - 2 * β) := by cas
  have hexpβ : N ^ β * N ^ (1 - 2 * β) = N ^ (-β) * N := by
    rw [← Real.rpow_add hN, show β + (1 - 2 * β) = -β + 1 by ring, Real.rpow_add hN, Real.rpow_one]
  have hq : 0 ≤ G * ξ * N ^ (1 - 2 * β) := mul_nonneg (mul_nonneg hG hξ) (Real.rpow_nonneg hN.le _)
  calc K * (C * L * (G * N ^ (-(2 * β))) * (N ^ (2 * β) + N * 2 ^ m * (3 * ξ)))
      = K * (C * L * G * (1 + 3 * 2 ^ m * ξ * N ^ (1 - 2 * β))) := by grind
    _ ≤ K * (C * L * G * ((2 + 3 * 2 ^ m) * ξ * N ^ (1 - 2 * β))) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hCLG) hK
        linarith only [hone, show (2 + 3 * (2 : ℝ) ^ m) * ξ * N ^ (1 - 2 * β) =
          2 * ξ * N ^ (1 - 2 * β) + 3 * 2 ^ m * ξ * N ^ (1 - 2 * β) by ring]
    _ = (2 * K * C * (2 + 3 * 2 ^ m) * L) * (G * ξ * N ^ (1 - 2 * β)) / 2 := by ring
    _ ≤ N ^ β * (G * ξ * N ^ (1 - 2 * β)) / 2 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right habs hq) (by norm_num)
    _ = N ^ (-β) * (G * (N * ξ)) / 2 := by linear_combination (G * ξ / 2) * hexpβ

/-- The vorticity part of a piece that is the single mode `g y * cos (phase y)` with `l = 1, q = 0`.
-/
theorem realOm_single_mode {X : ℝ → R2 → ℝ} {N t : ℝ} {P : Pres2} {g : R2 → ℝ} (hL : P.om.L = 1)
    (hg10 : P.om.g 1 0 t = g)
    (hgz : ∀ (l : ℕ) (q : Fin 2), (l, q) ≠ (1, (0 : Fin 2)) → P.om.g l q t = fun _ ↦ 0) (x : R2) :
    Pres2.realOm X N P t x = g x * Real.cos (Pres2.phase X N 1 0 t x) := by
  unfold Pres2.realOm
  rw [hL]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Fin.sum_univ_two, zero_add]
  rw [hgz 0 0 (by decide), hgz 0 1 (by decide), hgz 1 1 (by decide), hg10]
  simp

/-- Proposition 4.9(iv'), the layer at the half period point. Above a threshold, the temperature
gradient of the layer at `xHalf` is `Θ ξ` up to `N ^ (-β) growth θ_seed |ξ|`, and the vorticity
there is `Ω` up to `N ^ (-β) ν growth θ_seed`. -/
theorem layer_at_xHalf (Pr : Profiles) (β Cg : ℝ) :
    ∃ Nthr : ℝ, ∀ (p : LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : Background} (R : RecipeKin κ p.M B) (K : S4Const) (Nprev : ℝ),
      GaugeHyp κ p B K Nprev Cg → S4Hyp R p K → AmpBound p R →
      ∀ t ∈ Icc B.tIn B.τ,
        ‖siteGrad (fun y ↦ thetaLayer Pr p R Nprev t (xHalf p R t + y)) -
            R.Theta (ramp Pr B Nprev) p.thetaSeed t • R.xi p.N t‖ ≤
          p.N ^ (-p.β) * (R.growth t * p.thetaSeed * ‖R.xi p.N t‖) ∧
        |omegaLayer Pr p R Nprev t (xHalf p R t) - R.Omega p.N (ramp Pr B Nprev) p.thetaSeed t| ≤
          p.N ^ (-p.β) * (B.nu κ p.N * (R.growth t * p.thetaSeed)) := by
  classical
  by_cases hβ : 0 < β ∧ β ≤ 1 / 80
  swap
  · exact ⟨0, fun p hpβ _ ↦ absurd ⟨hpβ ▸ p.β_pos, hpβ ▸ p.β_le⟩ hβ⟩
  obtain ⟨hβ0, hβ1⟩ := hβ
  obtain ⟨Nenv, henv⟩ := exists_envBoundAt Pr β Cg
  obtain ⟨N0, h0⟩ := piece_smooth Pr β Cg
  obtain ⟨N2, hcorr2⟩ := corrector_small Pr β Cg 2
  choose C hC using henv
  set Mβ : ℕ := Nat.ceil (1 / β ^ 2) with hMβ
  obtain ⟨Csum, hCsum0, hCj⟩ := exists_max_le_of_dite (Mβ + 1) (1 ≤ ·) (C 0) (C 1)
  set Kβ : ℝ := (Mβ + 1) * ((2 : ℝ) ^ Mβ + 1) * 2 * 2 with hKβ
  have hKβ0 : 0 ≤ Kβ := by positivity
  clear_value Kβ
  set cχ0 : ℝ := Analysis.cn 0 Pr.χc
  obtain ⟨NA, hNA⟩ := polylog_absorb 15 |Cg| (1 - 2 * β) (by linarith)
  obtain ⟨NB, hNB⟩ := polylog_absorb 16 (3 * |Cg|) (3 * β) (by linarith)
  obtain ⟨NC, hNC⟩ := polylog_absorb (2 * Kβ * Csum * (2 + 3 * (2 : ℝ) ^ Mβ)) Csum β hβ0
  obtain ⟨ND, hND⟩ := polylog_absorb 5 (4 * |Cg|) (4 * β) (by linarith)
  obtain ⟨NE, hNE⟩ := polylog_absorb (3 * Kβ * (2 : ℝ) ^ Mβ * Csum) Csum β hβ0
  refine ⟨max (max (max Nenv N0) (max N2 (3 * cχ0))) (max (max NA NB) (max NC (max ND NE))), ?_⟩
  intro p hpβ hpN κ B R K Nprev hG hH hA t ht
  simp only [max_le_iff] at hpN
  obtain ⟨⟨⟨hNenv, hN0⟩, hN2, hNχ⟩, ⟨hNA', hNB'⟩, hNC', hND', hNE'⟩ := hpN
  have hNpos : 0 < p.N := Real.exp_pos _
  have hN1 : 1 ≤ p.N := (Real.one_lt_exp_iff.2 one_pos).le.trans hG.N_ge
  have hlog : 1 ≤ Real.log p.N := hG.one_le_log_N
  have hlog0 : 0 ≤ Real.log p.N := zero_le_one.trans hlog
  have hL1 : 1 ≤ Real.log p.N ^ |Cg| := Real.one_le_rpow hlog (abs_nonneg _)
  have hM : p.M = Mβ := by rw [hMβ, LayerParams.M, hpβ]
  have hwf := hH.wf
  have htIn : B.tIn ∈ Icc B.tIn B.τ := left_mem_Icc.2 hwf.tIn_lt.le
  have hsm := h0 p hpβ hN0 R K Nprev hG hH
  have hXd : Differentiable ℝ (R.X t) := (uLayer_decay_X_aux R t).differentiable (by simp)
  have hgauge : p.gauge Cg ≤ Real.log p.N ^ |Cg| := by
    unfold LayerParams.gauge; exact Real.rpow_le_rpow_of_exponent_le hlog (le_abs_self _)
  have hγ1 : 1 ≤ p.gammaStar := hG.one_le_gammaStar
  have hγ : p.gammaStar ≤ Real.log p.N ^ |Cg| := hG.gammaStar.trans hgauge
  have hCX0 : 0 < K.CX := K.CX_pos
  have hCX : K.CX ≤ Real.log p.N ^ |Cg| := hG.CX.trans hgauge
  have hCR : K.CR' ≤ Real.log p.N ^ |Cg| := hG.CR'.trans hgauge
  set GT : ℝ := R.growth t * p.thetaSeed with hGT
  have hGT0 : 0 ≤ GT := mul_nonneg (hA t ht).1 (Real.rpow_pos_of_pos hNpos _).le
  have hξhalf : 1 ≤ 2 * ‖R.xiN t‖ := by
    have h1 := (hH.stretch t ht).1
    have h2 : (1 / 2 : ℝ) ≤ (2 : ℝ) ^ (-(1 / 2 : ℝ)) := by cega
    linarith only [h2.trans h1]
  have hNabs : Real.log p.N ^ |Cg| * 15 ≤ p.N ^ (1 - 2 * p.β) := by
    have := hNA p.N hNA'; rw [← hpβ] at this; linarith only [this]
  have hN12 : 15 ≤ p.N ^ (1 - 2 * p.β) := le_trans (by linarith only [hL1]) hNabs
  have hell : p.ell = p.N ^ (-(2 * p.β)) := rfl
  set u : ℝ := K.CX * (p.gammaStar * p.ell) ^ 2 with hu
  have hu0 : 0 ≤ u := by positivity
  have hu16 : 16 * u ≤ p.N ^ (-p.β) := by
    have hB := hNB p.N hNB'
    rw [← hpβ] at hB
    have hγsq : p.gammaStar ^ 2 ≤ (Real.log p.N ^ |Cg|) ^ 2 :=
      pow_le_pow_left₀ (by linarith only [hγ1]) hγ 2
    have hL3 : Real.log p.N ^ |Cg| * (Real.log p.N ^ |Cg|) ^ 2 = Real.log p.N ^ (3 * |Cg|) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hlog0,
          ← Real.rpow_add (by linarith only [hlog])]; ring_nf
    have hCXγ : K.CX * p.gammaStar ^ 2 ≤ Real.log p.N ^ (3 * |Cg|) := by
      rw [← hL3]; exact mul_le_mul hCX hγsq (by positivity) (by positivity)
    have hexp : p.N ^ (3 * p.β) * p.ell ^ 2 = p.N ^ (-p.β) := by
      rw [hell, ← Real.rpow_natCast, ← Real.rpow_mul hNpos.le, ← Real.rpow_add hNpos]; ring_nf
    calc 16 * u = 16 * (K.CX * p.gammaStar ^ 2) * p.ell ^ 2 := by rw [hu]; ring
      _ ≤ 16 * Real.log p.N ^ (3 * |Cg|) * p.ell ^ 2 := by gcongr
      _ ≤ p.N ^ (3 * p.β) * p.ell ^ 2 := mul_le_mul_of_nonneg_right hB (sq_nonneg _)
      _ = p.N ^ (-p.β) := hexp
  have hNβ1 : p.N ^ (-p.β) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hN1 (by linarith only [p.β_pos])
  have hu1 : u ≤ 1 / 16 := by linarith only [hu16, hNβ1]
  have hX0 : R.X t 0 = 0 := by
    have h := (hH.phaseHX t ht).odd 0; rw [neg_zero] at h; linarith
  obtain ⟨hcore, hε, hdX⟩ := halfPeriod_phase (xt := xHalf p R t) rfl hXd hX0
    (fderiv_poly_eval_zero_apply (R.Xt t)) hξhalf hNpos hγ1 (by linarith only [hNabs, hγ])
    (hH.deform t ht B.tIn htIn) hu1 (hH.phaseHX t ht).grad_dev
  set ξn : ℝ := ‖R.xiN t‖ with hξn
  have hξn0 : 0 ≤ ξn := norm_nonneg _
  have hxi : ‖R.xi p.N t‖ = p.N * ξn := by
    change ‖p.N • R.xiN t‖ = _
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hNpos]
  set xt : R2 := xHalf p R t with hxt
  set ε : ℝ := p.N * R.X t xt - Real.pi with hεdef
  have hε1 : |ε| ≤ 1 / 2 := by linarith only [hε, hu1]
  clear_value GT ξn xt u ε
  have hL : (piece Pr p R Nprev 1).th.L = 1 := by rfl
  have hLom : (piece Pr p R Nprev 1).om.L = 1 := by rfl
  obtain ⟨hw0, hw1⟩ := ramp_mem_Icc Pr B Nprev t
  set A : ℝ := ramp Pr B Nprev t * GT with hAdef
  have hA0 : 0 ≤ A := mul_nonneg hw0 hGT0
  have hAle : A ≤ GT := mul_le_of_le_one_left hGT0 hw1
  have hΘA : R.Theta (ramp Pr B Nprev) p.thetaSeed t = A := by
    simp only [RecipeKin.Theta, hAdef, hGT]; ring
  obtain ⟨hf1, hfev⟩ := seed_eq_one_near Pr p.ell⁻¹ (R.Phi B.tIn t) xt hcore
  have hphase : Pres2.phase R.X p.N 1 0 t xt = ε + Real.pi := by
    simp [Pres2.phase, Analysis.slotPhase, hεdef]
  have hf : Differentiable ℝ Pr.f := Pr.hf.smooth.smooth.differentiable (by simp)
  have hlin : Differentiable ℝ (fun y : R2 ↦ p.ell⁻¹ • R.backLabel t B.tIn y) := fun y ↦
    ((R.Phi B.tIn t).hasFDerivAt.const_smul p.ell⁻¹).differentiableAt
  obtain ⟨hmain_d, hpd_main⟩ := realTh_single_mode_pd hXd hL
    (funext fun y ↦ (mainPiece_coef Pr p R Nprev t y).1)
    (fun l q h ↦ funext fun y ↦ ((mainPiece_coef Pr p R Nprev t y).2.2 l q h).1)
    ((((hf.comp hlin).const_mul p.thetaSeed).mul_const (R.growth t)).const_mul
      (ramp Pr B Nprev t)).neg
    (hfev.mono fun y hy ↦ by
      change -(ramp Pr B Nprev t *
          (p.thetaSeed * Pr.f (p.ell⁻¹ • R.Phi B.tIn t y) * R.growth t)) = -A
      rw [hy, hAdef, hGT]; ring) hphase
  have hM1 : 1 ≤ p.M := by rw [hM, hMβ]; exact Nat.one_le_ceil_iff.2 (by positivity)
  set Tb : ℝ := Csum * Real.log p.N ^ Csum * (GT * p.N ^ (-(2 * p.β))) *
    (p.N ^ (2 * p.β) + p.N * 2 ^ Mβ * (3 * ξn)) with hTb
  have hTb0 : 0 ≤ Tb := by positivity
  obtain ⟨hdS, hSbound⟩ := realTh_sum_pd_le R.X p.N t (fun j ↦ piece Pr p R Nprev (j + 2))
    (n := p.M - 1) (m := Mβ) (k := Mβ + 1) xt hTb0 (by omega)
    (fun j hj ↦ (piece_bands Pr p R Nprev (j + 2) (by omega)).1.trans
      (Nat.pow_le_pow_right (by norm_num) (by omega)))
    (fun j hj l q hl i ↦ by
      have hpos : 1 ≤ j + 2 := by omega
      obtain ⟨⟨hgs, hgc⟩, -, -⟩ := hsm (j + 2) hpos t ht l q
      obtain ⟨hC0le, hC1le⟩ := hCj (j + 2) hpos (Finset.mem_range.2 (by omega))
      have hE0 := (hC 0 (j + 2) hpos p hpβ hNenv R K Nprev hG hH hA t ht l q).1
      have hE1 := (hC 1 (j + 2) hpos p hpβ hNenv R K Nprev hG hH hA t ht l q).1
      have hb0 := cn_le_max_of_cnorm_le hE0
      have hb1 := cn_le_max_of_cnorm_le hE1
      have hes0 : 0 ≤ envScale p R (j + 2) t := by
        unfold envScale; rw [← hGT]; exact mul_nonneg hGT0 (Real.rpow_nonneg hNpos.le _)
      have hes : envScale p R (j + 2) t ≤ GT * p.N ^ (-(2 * p.β)) := by
        unfold envScale; rw [← hGT]
        refine mul_le_mul_of_nonneg_left ?_ hGT0
        refine Real.rpow_le_rpow_of_exponent_le hN1 ?_
        have hj1 : (1 : ℝ) ≤ (((j + 2 : ℕ) : ℝ) - 1) := by
          push_cast; linarith only [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
        nlinarith only [hj1, p.β_pos]
      have hlam0 : lamPow p 0 = 1 := by unfold lamPow; simp
      have hlam1 : lamPow p 1 = p.N ^ (2 * p.β) := by unfold lamPow; simp
      have hCL : ∀ {c : ℝ}, max c 0 ≤ Csum →
          max c 0 * Real.log p.N ^ Csum * envScale p R (j + 2) t ≤
          Csum * Real.log p.N ^ Csum * (GT * p.N ^ (-(2 * p.β))) := fun hc ↦
        mul_le_mul_of_nonneg_left hes
          (mul_nonneg (le_max_right _ _) (Real.rpow_nonneg hlog0 _)) |>.trans
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc (Real.rpow_nonneg hlog0 _))
            (mul_nonneg hGT0 (Real.rpow_nonneg hNpos.le _)))
      refine mode_sin_pd_le R.X q hXd hgs hgc hNpos.le ?_ ?_ (hdX i).2 (by exact_mod_cast hl)
      · refine hb0.trans
            ((max_mul_rpow_mul_mul_le hC0le hlog hes0 (by rw [hlam0]; exact zero_le_one)).trans ?_)
        rw [hlam0, mul_one]; exact hCL hC0le
      · refine hb1.trans ((max_mul_rpow_mul_mul_le hC1le hlog hes0
          (by rw [hlam1]; exact Real.rpow_nonneg hNpos.le _)).trans ?_)
        rw [hlam1]
        exact mul_le_mul_of_nonneg_right (hCL hC1le) (Real.rpow_nonneg hNpos.le _))
  have hlayer : thetaLayer Pr p R Nprev t = fun y ↦
      Pres2.realTh R.X p.N (piece Pr p R Nprev 1) t y +
      ∑ j ∈ Finset.range (p.M - 1), Pres2.realTh R.X p.N (piece Pr p R Nprev (j + 2)) t y := by
    funext y
    unfold thetaLayer
    rw [Finset.sum_range_succ']
    have hz : Pres2.realTh R.X p.N (piece Pr p R Nprev 0) t y = 0 := by
      simp [piece, pieceFam, Pres2.realTh, Pres2.zero, Analysis.Pres.zero]
    rw [hz, add_zero]
    have hrange : Finset.range p.M = Finset.range (p.M - 1 + 1) := by rw [Nat.sub_add_cancel hM1]
    rw [hrange, Finset.sum_range_succ']
    simp only [add_assoc, Nat.reduceAdd, zero_add]
    ring
  have hnu : 0 ≤ B.nu κ p.N := B.nu_nonneg κ hNpos.le
  have hNβ0 : 0 ≤ p.N ^ (-p.β) := Real.rpow_nonneg hNpos.le _
  constructor
  · rw [hΘA, hxi, hξn]
    refine siteGrad_half_sub_le hlayer (hmain_d xt) (hdS xt) hpd_main
        (fun i ↦ (hdX i).1) hA0 hAle hNpos
      (by rwa [hξn] at hξhalf) hε hε1 hu16 (hSbound.trans ?_)
    have hone : (1 : ℝ) ≤ 2 * ξn * p.N ^ (1 - 2 * p.β) := by
      nlinarith only [hξhalf, hN12, hξn0, hξn]
    have hCabs := hNC p.N hNC'
    rw [← hpβ] at hCabs
    rw [← hξn, show ((Mβ + 1 : ℕ) : ℝ) * ((2 ^ Mβ + 1) * 2 * 2 * Tb) =
        Kβ * Tb by rw [hKβ]; push_cast; ring]
    exact halfPeriod_tail_absorb hNpos hKβ0 (by positivity) hGT0 hξn0 hone hCabs
  · have hseed0 : 0 ≤ p.thetaSeed := (Real.rpow_pos_of_pos hNpos _).le
    set gω : R2 → ℝ := fun y ↦ -(ramp Pr B Nprev t *
      (B.nu κ p.N * 1 * (p.thetaSeed *
        Pr.f (p.ell⁻¹ • R.backLabel t B.tIn y) * R.whatD t))) with hgωdef
    have hgω10 : (piece Pr p R Nprev 1).om.g 1 0 t = gω :=
      funext fun y ↦ (mainPiece_coef Pr p R Nprev t y).2.1
    have hrealOm := realOm_single_mode (X := R.X) (N := p.N) hLom hgω10
      (fun l q h ↦ funext fun y ↦ ((mainPiece_coef Pr p R Nprev t y).2.2 l q h).2) xt
    have hgωxt : gω xt = -(ramp Pr B Nprev t * (B.nu κ p.N * (p.thetaSeed * R.whatD t))) := by
      change -(ramp Pr B Nprev t * (B.nu κ p.N * 1 *
        (p.thetaSeed * Pr.f (p.ell⁻¹ • R.Phi B.tIn t xt) * R.whatD t))) = _
      rw [hf1]; ring
    clear_value gω
    have hmainω : |Pres2.realOm R.X p.N (piece Pr p R Nprev 1) t xt -
        R.Omega p.N (ramp Pr B Nprev) p.thetaSeed t|
        ≤ p.N ^ (-p.β) * (B.nu κ p.N * GT) / 3 := by
      have hD := hND p.N hND'
      rw [← hpβ] at hD
      have hγsq : p.gammaStar ^ 2 ≤ (Real.log p.N ^ |Cg|) ^ 2 :=
        pow_le_pow_left₀ (by linarith only [hγ1]) hγ 2
      have hL4 : Real.log p.N ^ |Cg| * (Real.log p.N ^ |Cg| * (Real.log p.N ^ |Cg|) ^ 2) =
          Real.log p.N ^ (4 * |Cg|) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hlog0, ← Real.rpow_add (by linarith only [hlog]),
          ← Real.rpow_add (by linarith only [hlog])]; ring_nf
      have hell2 : p.N ^ (4 * p.β) * p.ell ^ 2 = 1 := by
        rw [hell, ← Real.rpow_natCast, ← Real.rpow_mul hNpos.le,
            ← Real.rpow_add hNpos]; ring_nf; simp
      have h5u : 5 * (K.CR' * u) ≤ 1 := by
        have hstep : K.CR' * u ≤ Real.log p.N ^ (4 * |Cg|) * p.ell ^ 2 := by
          rw [hu, ← hL4]
          have := mul_le_mul hCR (mul_le_mul hCX hγsq (sq_nonneg _) (Real.rpow_nonneg hlog0 _))
            (mul_nonneg hCX0.le (sq_nonneg _)) (Real.rpow_nonneg hlog0 _)
          calc K.CR' * (K.CX * (p.gammaStar * p.ell) ^ 2) =
                K.CR' * (K.CX * p.gammaStar ^ 2) * p.ell ^ 2 := by ring
            _ ≤ Real.log p.N ^ |Cg| *
                (Real.log p.N ^ |Cg| * (Real.log p.N ^ |Cg|) ^ 2) * p.ell ^ 2 :=
                mul_le_mul_of_nonneg_right this (sq_nonneg _)
        calc 5 * (K.CR' * u) ≤ 5 *
              (Real.log p.N ^ (4 * |Cg|) * p.ell ^ 2) := by linarith only [hstep]
          _ = (5 * Real.log p.N ^ (4 * |Cg|)) * p.ell ^ 2 := by ring
          _ ≤ p.N ^ (4 * p.β) * p.ell ^ 2 := mul_le_mul_of_nonneg_right hD (sq_nonneg _)
          _ = 1 := hell2
      rw [hrealOm, hgωxt, hphase, hGT]
      exact abs_mainOmega_half_sub_le hnu hw0 hw1 hseed0 (hA t ht).1
        (abs_whatD_le_of_s4Hyp R p K hH t ht) hε hu16 h5u
    set Tω : ℝ := B.nu κ p.N * 2 ^ Mβ *
        (Csum * Real.log p.N ^ Csum * (GT * p.N ^ (-(2 * p.β)))) with hTω
    have hTω0 : 0 ≤ Tω := by positivity
    have hcorrω : |∑ j ∈ Finset.range (p.M - 1),
        Pres2.realOm R.X p.N (piece Pr p R Nprev (j + 2)) t xt|
        ≤ p.N ^ (-p.β) * (B.nu κ p.N * GT) / 3 := by
      refine (abs_realOm_sum_le R.X p.N t (fun j ↦ piece Pr p R Nprev (j + 2)) (m := Mβ)
          (k := Mβ + 1) xt hTω0
        (by omega) (fun j hj ↦ (piece_bands Pr p R Nprev (j + 2) (by omega)).2.1.trans
          (Nat.pow_le_pow_right (by norm_num) (by omega))) (fun j hj l q hl ↦ ?_)).trans ?_
      · have hpos : 1 ≤ j + 2 := by omega
        obtain ⟨-, ⟨hgs, hgc⟩, -⟩ := hsm (j + 2) hpos t ht l q
        have hk0 : ContDiff ℝ 0 ((piece Pr p R Nprev (j + 2)).om.g l q t) := hgs.of_le (by simp)
        refine (Analysis.abs_iterPartial_le_cn
            (Analysis.cnorm_lt_top hk0 hgc).ne [] (by simp) xt).trans ?_
        obtain ⟨hC0le, -⟩ := hCj (j + 2) hpos (Finset.mem_range.2 (by omega))
        have hE0 := (hC 0 (j + 2) hpos p hpβ hNenv R K Nprev hG hH hA t ht l q).2
        have hlam0 : lamPow p 0 = 1 := by unfold lamPow; simp
        have hes0 : 0 ≤ envScale p R (j + 2) t := by
          unfold envScale; rw [← hGT]; exact mul_nonneg hGT0 (Real.rpow_nonneg hNpos.le _)
        have hes : envScale p R (j + 2) t ≤ GT * p.N ^ (-(2 * p.β)) := by
          unfold envScale; rw [← hGT]
          refine mul_le_mul_of_nonneg_left ?_ hGT0
          refine Real.rpow_le_rpow_of_exponent_le hN1 ?_
          have hj1 : (1 : ℝ) ≤ (((j + 2 : ℕ) : ℝ) - 1) := by
            push_cast; linarith only [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
          nlinarith only [hj1, p.β_pos]
        have hrw : B.nu κ p.N * l *
            (C 0 (j + 2) hpos * Real.log p.N ^ C 0 (j + 2) hpos *
              envScale p R (j + 2) t * lamPow p 0)
            = C 0 (j + 2) hpos * Real.log p.N ^ C 0 (j + 2) hpos *
              (B.nu κ p.N * l * envScale p R (j + 2) t) * 1 := by
          rw [hlam0]; ring
        rw [hrw] at hE0
        have hQ0 : 0 ≤ B.nu κ p.N * l * envScale p R (j + 2) t :=
          mul_nonneg (mul_nonneg hnu (Nat.cast_nonneg _)) hes0
        refine (cn_le_max_of_cnorm_le hE0).trans
            ((max_mul_rpow_mul_mul_le hC0le hlog hQ0 zero_le_one).trans ?_)
        rw [mul_one, hTω]
        have hl' : (l : ℝ) ≤ 2 ^ Mβ := by exact_mod_cast hl
        have hQle : B.nu κ p.N * l * envScale p R (j + 2) t ≤
            B.nu κ p.N * 2 ^ Mβ * (GT * p.N ^ (-(2 * p.β))) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hl' hnu) hes hes0 (mul_nonneg hnu (by positivity))
        calc max (C 0 (j + 2) hpos) 0 * Real.log p.N ^ Csum * (B.nu κ p.N * l *
            envScale p R (j + 2) t)
            ≤ Csum * Real.log p.N ^ Csum * (B.nu κ p.N * 2 ^ Mβ * (GT * p.N ^ (-(2 * p.β)))) :=
              mul_le_mul (mul_le_mul_of_nonneg_right hC0le (Real.rpow_nonneg hlog0 _)) hQle hQ0
                (mul_nonneg hCsum0 (Real.rpow_nonneg hlog0 _))
          _ = B.nu κ p.N * 2 ^ Mβ *
              (Csum * Real.log p.N ^ Csum * (GT * p.N ^ (-(2 * p.β)))) := by ring
      · have hEabs := hNE p.N hNE'
        rw [← hpβ] at hEabs
        have hexp2 : p.N ^ p.β * p.N ^ (-(2 * p.β)) = p.N ^ (-p.β) := by
          rw [← Real.rpow_add hNpos]; ring_nf
        calc ((Mβ + 1 : ℕ) : ℝ) * (((2 : ℝ) ^ Mβ + 1) * 2 * Tω)
            = (3 * Kβ * 2 ^ Mβ * Csum * Real.log p.N ^ Csum) *
              (B.nu κ p.N * GT * p.N ^ (-(2 * p.β))) / 6 := by
              rw [hTω, hKβ]; push_cast; ring
          _ ≤ p.N ^ p.β * (B.nu κ p.N * GT * p.N ^ (-(2 * p.β))) / 6 :=
              div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hEabs
                (mul_nonneg (mul_nonneg hnu hGT0) (Real.rpow_nonneg hNpos.le _))) (by norm_num)
          _ = p.N ^ (-p.β) * (B.nu κ p.N * GT) / 6 := by
            linear_combination (B.nu κ p.N * GT / 6) * hexp2
          _ ≤ p.N ^ (-p.β) * (B.nu κ p.N * GT) / 3 :=
              div_le_div_of_nonneg_left (mul_nonneg hNβ0 (mul_nonneg hnu hGT0))
                (by norm_num) (by norm_num)
    have hcorrχ : |corrCoeff Pr p R Nprev t * Pr.χc xt| ≤ p.N ^ (-p.β) * (B.nu κ p.N * GT) / 3 :=
      abs_mul_bump_le Pr.hχc.smooth Pr.hχc.compact xt hN1 (by linarith only [p.β_le]) hnu hGT0 hNχ
        (by rw [hGT]; exact (hcorr2 p hpβ hN2 R K Nprev hG hH hA t ht).1)
    have hsplitω : omegaLayer Pr p R Nprev t xt - R.Omega p.N (ramp Pr B Nprev) p.thetaSeed t
        = (Pres2.realOm R.X p.N (piece Pr p R Nprev 1) t xt -
          R.Omega p.N (ramp Pr B Nprev) p.thetaSeed t)
          + ∑ j ∈ Finset.range (p.M - 1), Pres2.realOm R.X p.N (piece Pr p R Nprev (j + 2)) t xt
          + corrCoeff Pr p R Nprev t * Pr.χc xt := by
      unfold omegaLayer omegaPieces
      rw [Finset.sum_range_succ']
      have hz : Pres2.realOm R.X p.N (piece Pr p R Nprev 0) t xt = 0 := by
        simp [piece, pieceFam, Pres2.realOm, Pres2.zero, Analysis.Pres.zero]
      rw [hz, add_zero]
      have hrange : Finset.range p.M = Finset.range (p.M - 1 + 1) := by rw [Nat.sub_add_cancel hM1]
      rw [hrange, Finset.sum_range_succ']
      simp only [add_assoc, Nat.reduceAdd, zero_add]
      ring
    rw [hsplitω]
    refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add hmainω hcorrω))
      hcorrχ).trans (le_of_eq (by ring)))

/-- The output of one stage, Proposition 4.9: what the tower needs to know about a layer built on
the background `B` with parameters `p`, kinematics `R`, landing time `T` and constants `Csz`,
`Csh`. -/
structure StageOutput (Pr : Profiles) (p : LayerParams) (B : Background) (R : RecipeKin κ M B)
    (Nprev tv T : ℝ) (Csz : ℕ → ℝ) (Csh : ℝ) : Prop where
  /-- If the background solves the forced Boussinesq equations with some forces, background plus
  layer solves them with those forces plus the layer's force, exactly. -/
  solves : ∀ (FoldTh FoldOm : ℝ → R2 → ℝ),
    (∀ t ∈ Icc B.tIn B.τ, ∀ x : R2,
      HasDerivWithinAt (fun s ↦ B.Th s x) (FoldTh t x - advect (B.U t) (B.Th t) x)
        (Icc B.tIn B.τ) t ∧
      HasDerivWithinAt (fun s ↦ B.Om s x)
        (FoldOm t x + κ * pd 0 (B.Th t) x - advect (B.U t) (B.Om t) x) (Icc B.tIn B.τ) t) →
    ∀ t ∈ Icc B.tIn B.τ, ∀ x : R2,
      HasDerivWithinAt (fun s ↦ B.Th s x + thetaLayer Pr p R Nprev s x)
        (FoldTh t x + FlayerTh Pr p R Nprev t x
          - advect (fun y ↦ B.U t y + uLayer Pr p R Nprev t y)
              (fun y ↦ B.Th t y + thetaLayer Pr p R Nprev t y) x) (Icc B.tIn B.τ) t ∧
      HasDerivWithinAt (fun s ↦ B.Om s x + omegaLayer Pr p R Nprev s x)
        (FoldOm t x + FlayerOm Pr p R Nprev t x
          + κ * pd 0 (fun y ↦ B.Th t y + thetaLayer Pr p R Nprev t y) x
          - advect (fun y ↦ B.U t y + uLayer Pr p R Nprev t y)
              (fun y ↦ B.Om t y + omegaLayer Pr p R Nprev t y) x) (Icc B.tIn B.τ) t
  /-- The force of the layer is at most `(M + 2) N ^ (-1/2)` in `C^m₀` plus velocity norm. -/
  force : ∀ t ∈ Icc B.tIn B.τ,
    Analysis.cnorm p.m0 (FlayerTh Pr p R Nprev t) +
      velCnorm p.m0 (biotSavart (FlayerOm Pr p R Nprev t)) ≤
      ENNReal.ofReal (((p.M : ℝ) + 2) * p.N ^ (-(1 / 2 : ℝ)))
  /-- `C^k` size of the temperature: at most `Csz k (log N) ^ (Csz k) θ_park N ^ k`. -/
  size_th : ∀ k : ℕ, ∀ t ∈ Icc B.tIn B.τ, Analysis.cnorm k (thetaLayer Pr p R Nprev t) ≤
    ENNReal.ofReal (Csz k * Real.log p.N ^ Csz k * p.thetaPark * p.N ^ (k : ℝ))
  /-- `C^k` size of the vorticity: at most `Csz k (log N) ^ (Csz k) ν θ_park N ^ k`. -/
  size_om : ∀ k : ℕ, ∀ t ∈ Icc B.tIn B.τ, Analysis.cnorm k (omegaLayer Pr p R Nprev t) ≤
    ENNReal.ofReal (Csz k * Real.log p.N ^ Csz k * B.nu κ p.N * p.thetaPark * p.N ^ (k : ℝ))
  /-- The temperature gradient at the origin is `-Θ ξ` up to `N ^ (-β) growth θ_seed |ξ|`. -/
  site_grad : ∀ t ∈ Icc B.tIn B.τ,
    ‖siteGrad (thetaLayer Pr p R Nprev t) + R.Theta (ramp Pr B Nprev) p.thetaSeed t • R.xi p.N t‖ ≤
      p.N ^ (-p.β) * (R.growth t * p.thetaSeed * ‖R.xi p.N t‖)
  /-- The vorticity gradient at the origin is zero. -/
  site_vort : ∀ t ∈ Icc B.tIn B.τ, siteGrad (omegaLayer Pr p R Nprev t) = 0
  /-- The velocity gradient at the origin is `-Ω shear(ξ)` up to
  `Csh (log N) ^ Csh |Ω| (N ^ (-1 + 2β) + N ^ (-4β)) + σ N ^ (-β/2)`. -/
  site_shear : ∀ t ∈ Icc B.tIn B.τ,
    ‖fderiv ℝ (uLayer Pr p R Nprev t) 0 + R.Omega p.N (ramp Pr B Nprev) p.thetaSeed t •
      shearCLM (R.xi p.N t)‖ ≤
      Csh * Real.log p.N ^ Csh * |R.Omega p.N (ramp Pr B Nprev) p.thetaSeed t| *
          (p.N ^ (-1 + 2 * p.β) + p.N ^ (-(4 * p.β))) + B.sigma κ * p.N ^ (-(p.β / 2))
  /-- The vorticity amplitude vanishes at the landing time `T`. -/
  parks : R.Omega p.N (ramp Pr B Nprev) p.thetaSeed T = 0
  /-- The temperature amplitude at the landing time is `θ_park`. -/
  parked_amp : R.Theta (ramp Pr B Nprev) p.thetaSeed T = p.thetaPark
  /-- The temperature is supported in the closed ball of radius `γ* ℓ`. -/
  supp_th : ∀ t ∈ Icc B.tIn B.τ,
    tsupport (thetaLayer Pr p R Nprev t) ⊆ Metric.closedBall (0 : R2) (p.gammaStar * p.ell)
  /-- The vorticity is supported in that ball together with the support of the bump `χ_c`. -/
  supp_om : ∀ t ∈ Icc B.tIn B.τ,
    tsupport (omegaLayer Pr p R Nprev t) ⊆
      Metric.closedBall (0 : R2) (p.gammaStar * p.ell) ∪ tsupport Pr.χc
  /-- The vorticity has integral zero. -/
  meanZero : ∀ t ∈ Icc B.tIn B.τ, ∫ x, omegaLayer Pr p R Nprev t x = 0
  /-- The velocity decays like `C/(1 + |x|²)` and is square integrable. -/
  decay : ∀ t ∈ Icc B.tIn B.τ, (∃ C : ℝ, ∀ x : R2, ‖uLayer Pr p R Nprev t x‖ ≤ C / (1 + ‖x‖ ^ 2)) ∧
    MemLp (uLayer Pr p R Nprev t) 2 volume

end Layer
end BoussinesqBlowup
