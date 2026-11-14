/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import PDE.FDeriv.PartialDeriv.WithinExtension

public import BoussinesqBlowup.Original.Layer.Iteration.ErrorRows.EnvelopeScale

/-!
# The frozen wave, quadratic and vorticity error rows

Bounds the frozen wave and quadratic rows of the temperature error that a piece passes on
(`cnorm_ftTh_frozen_le`, `cnorm_ftTh_quad_le`) and the Taylor row of the vorticity error
(`cnorm_ftOm_taylor_le`). The quadratic row uses that the partial sum of the first `n ≤ j` pieces
satisfies envelope hypotheses on every harmonic (`sumTo_envHyp`). The envelope scale, the envelope
bounds and the Taylor row of the temperature error are in
`BoussinesqBlowup.Layer.Iteration.ErrorRows.EnvelopeScale`.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff ENNReal
namespace BoussinesqBlowup
namespace Layer

open PDE
variable {κ : ℝ} {M : ℕ} {B : Background}

/-- Frozen wave row of the temperature error. Above a threshold, under the envelope bounds of the
first `j` pieces, the coefficients of `FtTh_frozen`, the difference between the local velocity of
piece `j` and its frozen plane wave velocity against the background temperature gradient, are at
most `C (log N) ^ C envScale_j N ^ (2βm) N ^ (-4β)` in `C^m`. -/
theorem cnorm_ftTh_frozen_le (Pr : Profiles) (β Cg : ℝ) :
    ∃ Nthr : ℝ, ∀ (m j : ℕ), 1 ≤ j → ∀ C₀ : ℝ, ∃ C : ℝ, ∀ (p : LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : Background} (R : RecipeKin κ p.M B) (K : S4Const) (Nprev : ℝ),
      GaugeHyp κ p B K Nprev Cg → S4Hyp R p K → AmpBound p R →
      EnvBoundUpTo Pr p R Nprev C₀ j (m + 2 * p.M + 3) →
      ∀ t ∈ Icc B.tIn B.τ, ∀ (l : ℕ) (s : Fin 2),
        Analysis.cnorm m ((Def46.FtTh_frozen R p.N (pieceFam Pr p R Nprev j) j).g l s t) ≤
          ENNReal.ofReal (C * Real.log p.N ^ C * envScale p R j t *
            lamPow p m * p.N ^ (-(4 * p.β))) := by
  by_cases hβ : 0 < β
  swap
  · exact ⟨0, fun m j _ C₀ ↦ ⟨0, fun p hp ↦ absurd (hp ▸ p.β_pos) hβ⟩⟩
  set Mβ : ℕ := Nat.ceil (1 / β ^ 2) with hMβ
  clear_value Mβ
  obtain ⟨N1, hN1⟩ := phaseHyp_of_gaugeHyp β Cg
  obtain ⟨N2, hN2⟩ := envHyp_of_envBoundUpTo Pr β Cg
  obtain ⟨N3, hN3⟩ := piece_smooth_auxMain Pr β Cg
  refine ⟨max N1 (max N2 N3), fun m j hj C₀ ↦ ?_⟩
  obtain ⟨Cf, hCf, ef, hfz⟩ := exists_cnormV_wS_vC_le (m + 2 * Mβ + 3)
  set A₀ : ℝ := 8 * Cf * 2 ^ ef * |C₀| with hA₀
  set a₀ : ℝ := |C₀| + |Cg| * ((ef : ℝ) + 5) with ha₀
  clear_value A₀ a₀
  refine ⟨max A₀ a₀, ?_⟩
  intro p hpβ hpN κ B R K Nprev hG hH hA hE t ht l s
  have hpN1 : N1 ≤ p.N := le_trans (le_max_left _ _) hpN
  have hpN2 : N2 ≤ p.N := le_trans ((le_max_left _ _).trans (le_max_right _ _)) hpN
  have hpN3 : N3 ≤ p.N := le_trans ((le_max_right _ _).trans (le_max_right _ _)) hpN
  have hpM : p.M = Mβ := by simp only [LayerParams.M, hpβ, hMβ]
  have hNe : Real.exp 1 ≤ p.N := hG.N_ge
  have hNpos : 0 < p.N := lt_of_lt_of_le (Real.exp_pos 1) hNe
  have hN0 : p.N ≠ 0 := hNpos.ne'
  have hN1' : 1 ≤ p.N := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hlog1 : 1 ≤ Real.log p.N := (Real.le_log_iff_exp_le hNpos).2 hNe
  have hlog0 : 0 ≤ Real.log p.N := by linarith
  have hg1 : 1 ≤ p.gauge Cg := K.P_one.trans hG.P
  have hg0 : 0 ≤ p.gauge Cg := by linarith
  have hgpow : ∀ k : ℕ, p.gauge Cg ^ k ≤ Real.log p.N ^ (|Cg| * k) := p.gauge_pow_le hlog1
  have hP : PhaseHyp (R.X t) p.M p.gammaStar K.CX (p.gammaStar * p.ell) :=
    hN1 p hpβ hpN1 R K Nprev hG hH t ht
  obtain ⟨hr, _, _, _, _⟩ := hN3 p hpβ hpN3 R K Nprev hG hH
  have hγ1 := hP.one_le_γ
  have hγ0 : 0 ≤ p.gammaStar := by linarith
  have hCX0 := hP.CX_pos
  have hN4g : 0 ≤ p.N ^ (-(4 * p.β)) := Real.rpow_nonneg hNpos.le _
  have hM1 : 1 ≤ p.M := by
    unfold LayerParams.M
    exact Nat.lt_ceil.mpr (by have := p.β_pos; push_cast; positivity)
  have hZj : pieceFam Pr p R Nprev j j = piece Pr p R Nprev j :=
    (pieceFam_stable Pr p R Nprev j j).1 le_rfl
  have hGi : ∀ i : Fin 2, B.G t i = pd i (B.Th t) 0 := fun i ↦ by
    fin_cases i <;> simp [Background.G, e]
  have hGb : ∀ i : Fin 2, |B.G t i| ≤ K.P ^ 2 := by
    intro i
    rw [hGi i]
    exact Analysis.abs_iteratedPartialDeriv_le_of_cnormOn (by have := K.P_one; positivity)
        (hH.taylorTh t ht 1 (by nlinarith)) [i]
      (by simp) 0 (Metric.mem_ball_self (by norm_num))
  set cc : Fin 2 → ℝ := fun i ↦ perp ((l : ℝ) • R.xi p.N t) i / ‖(l : ℝ) • R.xi p.N t‖ ^ 2 with hcc
  have hF : ∀ (i : Fin 2) (x : R2),
      (uFrPres (R.xi p.N) (pieceFam Pr p R Nprev j j).om i).g l s t x =
      (pieceFam Pr p R Nprev j j).om.g l s t x * cc i := by
    intro i x
    change (∑ q : Fin 2, requad q ((pieceFam Pr p R Nprev j j).om.g l q t x *
        perp ((l : ℝ) • R.xi p.N t) i /
      ‖(l : ℝ) • R.xi p.N t‖ ^ 2) 0 s) = _
    rw [Fin.sum_univ_two, hcc]
    obtain rfl | rfl : s = 0 ∨ s = 1 := by fin_cases s <;> simp
    · simp only [requad, Fin.isValue, ↓reduceIte, one_ne_zero]; ring
    · simp only [requad, Fin.isValue, ↓reduceIte, one_ne_zero]; ring
  have hU0 : ∀ (i : Fin 2), (uMpres p.M R.X p.N (pieceFam Pr p R Nprev j j).om i).g 0 s t =
      fun _ ↦ 0 :=
    fun i ↦ piece_smooth_auxUM0 p.M R.X p.N _ i s t
  have hZ0 : (pieceFam Pr p R Nprev j j).om.g 0 s t = fun _ ↦ 0 := by
    rw [hZj]; exact (piece_bands Pr p R Nprev j hj).2.2.2.2.2.1 s t
  have hshape : ∀ (ll : ℕ) (x : R2),
      (Def46.FtTh_frozen R p.N (pieceFam Pr p R Nprev j) j).g ll s t x =
      (if ll ≤ max (pieceFam Pr p R Nprev j j).om.L (pieceFam Pr p R Nprev j j).om.L then
        B.G t 0 *
            ((if ll ≤ (pieceFam Pr p R Nprev j j).om.L then
              (uMpres p.M R.X p.N (pieceFam Pr p R Nprev j j).om 0).g ll s t x else 0) +
          (if ll ≤ (pieceFam Pr p R Nprev j j).om.L then
            -((uFrPres (R.xi p.N) (pieceFam Pr p R Nprev j j).om 0).g ll s t x) else 0)) else 0) +
      (if ll ≤ max (pieceFam Pr p R Nprev j j).om.L (pieceFam Pr p R Nprev j j).om.L then
        B.G t 1 *
            ((if ll ≤ (pieceFam Pr p R Nprev j j).om.L then
              (uMpres p.M R.X p.N (pieceFam Pr p R Nprev j j).om 1).g ll s t x else 0) +
          (if ll ≤ (pieceFam Pr p R Nprev j j).om.L then
            -((uFrPres (R.xi p.N) (pieceFam Pr p R Nprev j j).om 1).g ll s t x) else 0)) else 0) :=
    fun ll x ↦ rfl
  rcases Nat.eq_zero_or_pos l with rfl | hl1
  · have e : (Def46.FtTh_frozen R p.N (pieceFam Pr p R Nprev j) j).g 0 s t = fun _ ↦ 0 := by
      funext x
      rw [hshape 0 x, hF 0 x, hF 1 x, hU0 0, hU0 1, hZ0]; simp
    rw [e]; exact cnorm_zero_fun_le m _
  by_cases hlL : l ≤ (pieceFam Pr p R Nprev j j).om.L
  swap
  · have e : (Def46.FtTh_frozen R p.N (pieceFam Pr p R Nprev j) j).g l s t = fun _ ↦ 0 := by
      funext x
      rw [hshape l x, max_self]
      simp only [ite_eq_right hlL, add_zero]
    rw [e]; exact cnorm_zero_fun_le m _
  set U : Fin 2 → R2 → ℝ :=
    fun i ↦ (uMpres p.M R.X p.N (pieceFam Pr p R Nprev j j).om i).g l s t with hU
  set W : Fin 2 → R2 → ℝ :=
    fun i x ↦ U i x - (pieceFam Pr p R Nprev j j).om.g l s t x * cc i with hW
  have e : (Def46.FtTh_frozen R p.N (pieceFam Pr p R Nprev j) j).g l s t = fun x ↦
      B.G t 0 * W 0 x + B.G t 1 * W 1 x := by
    funext x
    rw [hshape l x, max_self]
    simp only [ite_eq_left hlL]
    rw [hF 0 x, hF 1 x]
    simp only [hW, hU]
    ring
  set G0 : ℝ := max 0 (B.nu κ p.N * l * (C₀ * Real.log p.N ^ C₀ * envScale p R j t)) with hG0
  set lam : ℝ := p.N ^ (2 * p.β) with hlam
  clear_value G0 lam
  have hEnv : ∀ q : Fin 2, EnvHyp ((pieceFam Pr p R Nprev j j).om.g l q t) (p.gammaStar * p.ell)
      G0 lam (p.N * l)
      (m + 2 * Mβ + 3) := by
    intro q
    rw [hZj, ← hpM, hG0, hlam]
    exact (hN2 p hpβ hpN2 R K Nprev hG hH C₀ j (m + 2 * p.M + 3) hE j hj le_rfl t ht l hl1 q).2
  have hG00 : 0 ≤ G0 := by rw [hG0]; exact le_max_left _ _
  have hlam1 : 1 ≤ lam := (hEnv 0).one_le_lam
  have hlam0 : 0 < lam := by linarith
  set Bw : ℝ := Cf * (p.gammaStar + K.CX) ^ ef *
    (G0 / (p.N * l) * ((p.gammaStar * p.ell) ^ 2 + lam / (p.N * l)) * lam ^ m) with hBw
  clear_value Bw
  have hBw0 : 0 ≤ Bw := by rw [hBw]; positivity
  have hwb : ∀ q : Fin 2, cnormV m (wS p.N l (R.X t) ((pieceFam Pr p R Nprev j j).om.g l q t) p.M) ≤
      ENNReal.ofReal Bw ∧
      cnormV m (vC p.N l (R.X t) ((pieceFam Pr p R Nprev j j).om.g l q t) p.M) ≤
        ENNReal.ofReal Bw := by
    intro q
    have h := hfz (R.X t) p.M p.gammaStar K.CX (p.gammaStar * p.ell) hP p.N hN1' l hl1 _ G0
        lam (hEnv q) m p.M
      (by rw [hpM]; omega)
    rw [hBw]; exact h
  have hVel := fun q : Fin 2 ↦
      uMpacket_eq_vParts (R.X t) p.M p.gammaStar K.CX (p.gammaStar * p.ell) hP
    p.N hN1' l hl1 ((pieceFam Pr p R Nprev j j).om.g l q t) (hEnv q).smooth (hEnv q).supp
  have hgs : ∀ q : Fin 2, ContDiff ℝ ∞ ((pieceFam Pr p R Nprev j j).om.g l q t) :=
    fun q ↦ (hEnv q).smooth
  have hXi : (l : ℝ) • R.xi p.N t = (l : ℝ) • (p.N • gradV (R.X t) 0) := by
    rw [xi_eq_smul_gradV R hM1]
  have pick : ∀ (v : R2 → R2) (k : Fin 2) {b : ℝ≥0∞}, cnormV m v ≤ b →
      Analysis.cnorm m (fun x ↦ v x k) ≤ b := by
    intro v k b hv
    obtain rfl | rfl : k = 0 ∨ k = 1 := by fin_cases k <;> simp
    · exact (le_max_left _ _).trans hv
    · exact (le_max_right _ _).trans hv
  have hwSs : ∀ (q k : Fin 2),
      ContDiff ℝ ∞ (fun x ↦ wS p.N l (R.X t) ((pieceFam Pr p R Nprev j j).om.g l q t) p.M x k) := by
    intro q k
    have e1 : (fun x ↦ wS p.N l (R.X t) ((pieceFam Pr p R Nprev j j).om.g l q t) p.M x k) = fun x ↦
        (vParS p.N l (R.X t) ((pieceFam Pr p R Nprev j j).om.g l q t) p.M x k +
          vPerpS p.N l (R.X t) ((pieceFam Pr p R Nprev j j).om.g l q t) p.M x k) -
        (pieceFam Pr p R Nprev j j).om.g l q t x *
          (perp ((l : ℝ) • (p.N • gradV (R.X t) 0)) k / ‖(l : ℝ) •
            (p.N • gradV (R.X t) 0)‖ ^ 2) := by
      funext x; rw [wS_apply]; simp only [vS, PiLp.add_apply]
    rw [e1]
    exact (((hVel q).1 k).1.add ((hVel q).1 k).2.2.1).sub ((hgs q).mul contDiff_const)
  have hvCs : ∀ (q k : Fin 2),
      ContDiff ℝ ∞ (fun x ↦ vC p.N l (R.X t) ((pieceFam Pr p R Nprev j j).om.g l q t) p.M x k) := by
    intro q k
    have e1 : (fun x ↦ vC p.N l (R.X t) ((pieceFam Pr p R Nprev j j).om.g l q t) p.M x k) = fun x ↦
        vParC p.N l (R.X t) ((pieceFam Pr p R Nprev j j).om.g l q t) p.M x k +
          vPerpC p.N l (R.X t) ((pieceFam Pr p R Nprev j j).om.g l q t) p.M x k := by rfl
    rw [e1]
    exact ((hVel q).1 k).2.1.add ((hVel q).1 k).2.2.2
  have hWeq : ∀ i : Fin 2, (s = 0 → W i = fun x ↦
        wS p.N l (R.X t) ((pieceFam Pr p R Nprev j j).om.g l 0 t) p.M x i +
          -(vC p.N l (R.X t) ((pieceFam Pr p R Nprev j j).om.g l 1 t) p.M x i)) ∧
      (s = 1 → W i = fun x ↦
        vC p.N l (R.X t) ((pieceFam Pr p R Nprev j j).om.g l 0 t) p.M x i +
          wS p.N l (R.X t) ((pieceFam Pr p R Nprev j j).om.g l 1 t) p.M x i) := by
    intro i
    constructor
    · rintro rfl
      funext x
      rw [wS_apply, hW, hU, hcc, hXi]
      simp only [vC, vS, PiLp.add_apply]
      change (∑ q : Fin 2, requad q
          (uMpacket p.M p.N (fun y ↦ (l : ℝ) * R.X t y)
            ((pieceFam Pr p R Nprev j j).om.g l q t) i x).1
        (uMpacket p.M p.N (fun y ↦ (l : ℝ) * R.X t y)
          ((pieceFam Pr p R Nprev j j).om.g l q t) i x).2 0) - _ = _
      rw [Fin.sum_univ_two]
      simp only [requad, Fin.isValue, ↓reduceIte, one_ne_zero]
      rw [show (fun y ↦ (l : ℝ) * R.X t y) = phiL l (R.X t) from rfl,
          ((hVel 0).2 i x).1, ((hVel 1).2 i x).2]
      ring
    · rintro rfl
      funext x
      rw [wS_apply, hW, hU, hcc, hXi]
      simp only [vC, vS, PiLp.add_apply]
      change (∑ q : Fin 2, requad q
          (uMpacket p.M p.N (fun y ↦ (l : ℝ) * R.X t y)
            ((pieceFam Pr p R Nprev j j).om.g l q t) i x).1
        (uMpacket p.M p.N (fun y ↦ (l : ℝ) * R.X t y)
          ((pieceFam Pr p R Nprev j j).om.g l q t) i x).2 1) - _ = _
      rw [Fin.sum_univ_two]
      simp only [requad, Fin.isValue, ↓reduceIte, one_ne_zero]
      rw [show (fun y ↦ (l : ℝ) * R.X t y) = phiL l (R.X t) from rfl,
          ((hVel 0).2 i x).2, ((hVel 1).2 i x).1]
      ring
  have hWb : ∀ i : Fin 2, ContDiff ℝ ∞ (W i) ∧ Analysis.cnorm m (W i) ≤
      ENNReal.ofReal (Bw + Bw) := by
    intro i
    obtain rfl | rfl : s = 0 ∨ s = 1 := by fin_cases s <;> simp
    · rw [(hWeq i).1 rfl]
      exact ⟨(hwSs 0 i).add (hvCs 1 i).neg,
          cnorm_add_le_ofReal (hwSs 0 i) (hvCs 1 i).neg hBw0 hBw0
        (pick _ i (hwb 0).1) (cnorm_neg_le hBw0 (pick _ i (hwb 1).2))⟩
    · rw [(hWeq i).2 rfl]
      exact ⟨(hvCs 0 i).add (hwSs 1 i),
          cnorm_add_le_ofReal (hvCs 0 i) (hwSs 1 i) hBw0 hBw0
        (pick _ i (hwb 0).2) (pick _ i (hwb 1).1)⟩
  rw [e]
  have hterm : ∀ i : Fin 2, Analysis.cnorm m (fun x ↦ B.G t i * W i x) ≤
      ENNReal.ofReal (K.P ^ 2 * (Bw + Bw)) := fun i ↦
    (cnorm_const_mul_le_of_le (by positivity) (hWb i).2 (B.G t i)).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (hGb i) (by positivity)))
  have hP0 : 0 ≤ K.P := le_trans zero_le_one K.P_one
  refine (cnorm_add_le_ofReal (contDiff_const.mul (hWb 0).1)
      (contDiff_const.mul (hWb 1).1)
    (by positivity) (by positivity) (hterm 0) (hterm 1)).trans (ENNReal.ofReal_le_ofReal ?_)
  have henv0 : 0 ≤ envScale p R j t := by
    unfold envScale
    have := (hA t ht).1
    have : 0 < p.thetaSeed := by unfold LayerParams.thetaSeed; exact Real.rpow_pos_of_pos hNpos _
    positivity
  have hν0 : 0 ≤ B.nu κ p.N := by unfold Background.nu; positivity
  have hνN : B.nu κ p.N / p.N ≤ p.gauge Cg := by
    have eν : B.nu κ p.N / p.N = Real.sqrt (κ / B.Aflat) := by unfold Background.nu; field_simp
    rw [eν]
    obtain ⟨hk0, hk1, -⟩ := hG.kappa
    have hA1 := hG.Aflat.1
    have h1 : κ / B.Aflat ≤ p.gauge Cg := (div_le_self hk0.le hA1).trans hk1
    calc Real.sqrt (κ / B.Aflat) ≤ Real.sqrt (p.gauge Cg) := Real.sqrt_le_sqrt h1
      _ ≤ p.gauge Cg := (Real.sqrt_le_left hg0).mpr (le_self_pow₀ hg1 two_ne_zero)
  have hG0le : G0 / (p.N * l) ≤ p.gauge Cg * |C₀| * Real.log p.N ^ |C₀| * envScale p R j t := by
    have hC : C₀ * Real.log p.N ^ C₀ ≤ |C₀| * Real.log p.N ^ |C₀| := by
      rcases le_or_gt 0 C₀ with hc | hc
      · rw [abs_of_nonneg hc]
      · have h1 : C₀ * Real.log p.N ^ C₀ ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg hc.le (Real.rpow_nonneg hlog0 _)
        have h2 : 0 ≤ |C₀| * Real.log p.N ^ |C₀| := by positivity
        linarith
    have h1 : G0 ≤ B.nu κ p.N * l * (|C₀| * Real.log p.N ^ |C₀| * envScale p R j t) := by
      rw [hG0]
      refine max_le (by positivity) ?_
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hC henv0) (by positivity)
    calc G0 / (p.N * l) ≤ B.nu κ p.N * l *
          (|C₀| * Real.log p.N ^ |C₀| * envScale p R j t) / (p.N * l) :=
          div_le_div_of_nonneg_right h1 (by positivity)
      _ = (B.nu κ p.N / p.N) * (|C₀| * Real.log p.N ^ |C₀| * envScale p R j t) := by
          field_simp
      _ ≤ p.gauge Cg * (|C₀| * Real.log p.N ^ |C₀| * envScale p R j t) :=
          mul_le_mul_of_nonneg_right hνN (by positivity)
      _ = _ := by ring
  have hγg : p.gammaStar ≤ p.gauge Cg := hG.gammaStar
  have hCXg : K.CX ≤ p.gauge Cg := hG.CX
  have hPg : K.P ≤ p.gauge Cg := hG.P
  have hF2 : (p.gammaStar + K.CX) ^ ef ≤ 2 ^ ef * p.gauge Cg ^ ef := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) (by linarith) _
  have hP2 : K.P ^ 2 ≤ p.gauge Cg ^ 2 := pow_le_pow_left₀ hP0 hPg _
  have hell2 : p.ell ^ 2 = p.N ^ (-(4 * p.β)) := by
    unfold LayerParams.ell
    rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]; congr 1; push_cast; ring
  have hmix : (p.gammaStar * p.ell) ^ 2 + lam / (p.N * l) ≤
      2 * p.gauge Cg ^ 2 * p.N ^ (-(4 * p.β)) := by
    have hl1' : (1 : ℝ) ≤ l := by exact_mod_cast hl1
    have h1 : lam / (p.N * l) ≤ lam / p.N := by
      apply div_le_div_of_nonneg_left hlam0.le hNpos; nlinarith
    have h2 : lam / p.N = p.N ^ (2 * p.β - 1) := by
      rw [hlam, Real.rpow_sub hNpos, Real.rpow_one]
    have h3 : p.N ^ (2 * p.β - 1) ≤ p.N ^ (-(4 * p.β)) :=
      Real.rpow_le_rpow_of_exponent_le hN1' (by linarith [p.β_le])
    have h4 : (p.gammaStar * p.ell) ^ 2 ≤ p.gauge Cg ^ 2 * p.N ^ (-(4 * p.β)) := by
      rw [mul_pow, hell2]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hγ0 hγg _) hN4g
    have h5 : p.N ^ (-(4 * p.β)) ≤ p.gauge Cg ^ 2 * p.N ^ (-(4 * p.β)) :=
      le_mul_of_one_le_left hN4g (one_le_pow₀ hg1)
    linarith
  have hlamPow : lam ^ m = lamPow p m := by
    rw [hlam, lamPow, ← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]
  have hX0 : 0 ≤ envScale p R j t * lamPow p m * p.N ^ (-(4 * p.β)) := by
    have : 0 ≤ lamPow p m := Real.rpow_nonneg hNpos.le _
    positivity
  have hlp : 0 ≤ lamPow p m := Real.rpow_nonneg hNpos.le _
  have step1 : K.P ^ 2 * (Bw + Bw) + K.P ^ 2 * (Bw + Bw) ≤
      A₀ * p.gauge Cg ^ (ef + 5) * Real.log p.N ^ |C₀| *
        (envScale p R j t * lamPow p m * p.N ^ (-(4 * p.β))) := by
    have eq : K.P ^ 2 * (Bw + Bw) + K.P ^ 2 * (Bw + Bw) =
        (4 * Cf) * K.P ^ 2 * (p.gammaStar + K.CX) ^ ef * (G0 / (p.N * l)) *
          ((p.gammaStar * p.ell) ^ 2 + lam / (p.N * l)) * lam ^ m := by
      rw [hBw]
      generalize (p.gammaStar + K.CX) ^ ef = ge
      generalize G0 / (p.N * l) = gl
      generalize (p.gammaStar * p.ell) ^ 2 + lam / (p.N * l) = mx
      ring
    rw [eq, hlamPow]
    calc (4 * Cf) * K.P ^ 2 * (p.gammaStar + K.CX) ^ ef * (G0 / (p.N * l)) *
          ((p.gammaStar * p.ell) ^ 2 + lam / (p.N * l)) * lamPow p m
        ≤ (4 * Cf) * p.gauge Cg ^ 2 * (2 ^ ef * p.gauge Cg ^ ef) *
          (p.gauge Cg * |C₀| * Real.log p.N ^ |C₀| * envScale p R j t) *
            (2 * p.gauge Cg ^ 2 * p.N ^ (-(4 * p.β))) * lamPow p m := by
          apply mul_le_mul_of_nonneg_right _ hlp
          apply mul_le_mul _ hmix (by positivity) (by positivity)
          apply mul_le_mul _ hG0le (by positivity) (by positivity)
          apply mul_le_mul _ hF2 (by positivity) (by positivity)
          exact mul_le_mul_of_nonneg_left hP2 (by positivity)
      _ = A₀ * p.gauge Cg ^ (ef + 5) * Real.log p.N ^ |C₀| *
          (envScale p R j t * lamPow p m * p.N ^ (-(4 * p.β))) := by
          rw [hA₀]
          generalize p.gauge Cg = g
          generalize Real.log p.N ^ |C₀| = LC
          generalize p.N ^ (-(4 * p.β)) = N4
          generalize envScale p R j t = ev
          generalize lamPow p m = lp
          ring
  refine step1.trans ?_
  have hgp := hgpow (ef + 5)
  have hLa : p.gauge Cg ^ (ef + 5) * Real.log p.N ^ |C₀| ≤ Real.log p.N ^ a₀ := by
    calc p.gauge Cg ^ (ef + 5) * Real.log p.N ^ |C₀| ≤ Real.log p.N ^ (|Cg| * ((ef + 5 : ℕ) : ℝ)) *
          Real.log p.N ^ |C₀| :=
          mul_le_mul_of_nonneg_right hgp (Real.rpow_nonneg hlog0 _)
      _ = Real.log p.N ^ a₀ := by
          rw [← Real.rpow_add (by linarith), ha₀]; congr 1; push_cast; ring
  have hA0C : A₀ ≤ max A₀ a₀ := le_max_left _ _
  have haC : Real.log p.N ^ a₀ ≤ Real.log p.N ^ (max A₀ a₀) :=
    Real.rpow_le_rpow_of_exponent_le hlog1 (le_max_right _ _)
  have hA00 : 0 ≤ A₀ := by rw [hA₀]; positivity
  calc A₀ * p.gauge Cg ^ (ef + 5) * Real.log p.N ^ |C₀| * (envScale p R j t *
      lamPow p m * p.N ^ (-(4 * p.β)))
      = A₀ * (p.gauge Cg ^ (ef + 5) * Real.log p.N ^ |C₀|) *
        (envScale p R j t * lamPow p m * p.N ^ (-(4 * p.β))) := by
        linarith
    _ ≤ (max A₀ a₀) * Real.log p.N ^ (max A₀ a₀) *
        (envScale p R j t * lamPow p m * p.N ^ (-(4 * p.β))) := by
        apply mul_le_mul_of_nonneg_right _ hX0
        exact mul_le_mul hA0C (hLa.trans haC) (by positivity) (le_trans hA00 hA0C)
    _ = _ := by ring

/-- In a finite sum of presentations each summand has at most as many harmonics as the sum. -/
private theorem pres2_L_le_sum_L (F : ℕ → Pres2) :
    ∀ n, ∀ i < n, (F i).th.L ≤ (Pres2.sum F n).th.L ∧ (F i).om.L ≤ (Pres2.sum F n).om.L
  | 0, i, hi => absurd hi (Nat.not_lt_zero i)
  | n + 1, i, hi => by
      change (F i).th.L ≤ max (Pres2.sum F n).th.L (F n).th.L ∧
          (F i).om.L ≤ max (Pres2.sum F n).om.L (F n).om.L
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | h
      · obtain ⟨h1, h2⟩ := pres2_L_le_sum_L F n i h
        exact ⟨h1.trans (le_max_left _ _), h2.trans (le_max_left _ _)⟩
      · subst h; exact ⟨le_max_right _ _, le_max_right _ _⟩

/-- The coefficients of a finite sum of presentations are the sums of the coefficients. -/
theorem pres2_sum_coef (F : ℕ → Pres2) (l : ℕ) (s : Fin 2) (t : ℝ) (x : R2) :
    ∀ n, (Pres2.sum F n).th.g l s t x = ∑ i ∈ Finset.range n, (F i).th.coef l s t x ∧
      (Pres2.sum F n).om.g l s t x = ∑ i ∈ Finset.range n, (F i).om.coef l s t x
  | 0 => by simp [Pres2.sum, Pres2.zero, Analysis.Pres.zero]
  | n + 1 => by
      obtain ⟨ih1, ih2⟩ := pres2_sum_coef F l s t x n
      have hL := pres2_L_le_sum_L F n
      constructor
      · change (Pres2.sum F n).th.coef l s t x + (F n).th.coef l s t x = _
        rw [Finset.sum_range_succ, ← ih1]
        congr 1
        unfold Analysis.Pres.coef
        split_ifs with h
        · rfl
        · rw [ih1]
          refine (Finset.sum_eq_zero fun i hi ↦ ?_).symm
          have := (hL i (Finset.mem_range.mp hi)).1
          unfold Analysis.Pres.coef
          rw [ite_eq_right (by omega)]
      · change (Pres2.sum F n).om.coef l s t x + (F n).om.coef l s t x = _
        rw [Finset.sum_range_succ, ← ih2]
        congr 1
        unfold Analysis.Pres.coef
        split_ifs with h
        · rfl
        · rw [ih2]
          refine (Finset.sum_eq_zero fun i hi ↦ ?_).symm
          have := (hL i (Finset.mem_range.mp hi)).2
          unfold Analysis.Pres.coef
          rw [ite_eq_right (by omega)]

/-- `EnvHyp` is monotone in its size. -/
theorem envHyp_mono_size {g : R2 → ℝ} {ℓ' G0 G0' lam Nl : ℝ} {imax : ℕ}
    (h : EnvHyp g ℓ' G0 lam Nl imax) (hle : G0 ≤ G0') : EnvHyp g ℓ' G0' lam Nl imax := by
  refine ⟨h.smooth, h.supp, h.G0_nonneg.trans hle, h.one_le_lam, h.lam_le, h.lam_ell, fun i hi ↦ ?_⟩
  refine (h.bound i hi).trans (ENNReal.ofReal_le_ofReal ?_)
  exact mul_le_mul_of_nonneg_right hle (pow_nonneg (by linarith [h.one_le_lam]) _)

/-- A sum of `n` envelopes of size `G` is an envelope of size `n G`. -/
theorem envHyp_sum_range {ℓ' G lam Nl : ℝ} {imax : ℕ} (f : ℕ → R2 → ℝ) (n : ℕ)
    (hG : 0 ≤ G) (hlam1 : 1 ≤ lam) (hlamN : lam ≤ Nl) (hlamℓ : 1 ≤ lam * ℓ')
    (h : ∀ i < n, EnvHyp (f i) ℓ' G lam Nl imax) :
    EnvHyp (fun x ↦ ∑ i ∈ Finset.range n, f i x) ℓ' (n * G) lam Nl imax := by
  have hs : ∀ i ∈ Finset.range n, ContDiff ℝ ∞ (fun x ↦ f i x) := fun i hi ↦
    (h i (Finset.mem_range.mp hi)).smooth
  refine ⟨ContDiff.sum hs, ?_, by positivity, hlam1, hlamN, hlamℓ, fun i hi ↦ ?_⟩
  · induction n with
    | zero =>
        simp only [Finset.range_zero, Finset.sum_empty]
        intro x hx
        exfalso
        have : tsupport (fun _ : R2 ↦ (0 : ℝ)) = ∅ := by norm_num
        rw [this] at hx; exact hx
    | succ n ih =>
        have hfun : (fun x ↦ ∑ i ∈ Finset.range (n + 1), f i x) =
            fun x ↦ (∑ i ∈ Finset.range n, f i x) + f n x := by
          funext x; rw [Finset.sum_range_succ]
        rw [hfun]
        refine (tsupport_add (fun x ↦ ∑ i ∈ Finset.range n, f i x) (f n)).trans
          (Set.union_subset (ih (fun i hi ↦ h i (by omega)) (fun i hi ↦ hs i
            (Finset.mem_range.mpr (by have := Finset.mem_range.mp hi; omega)))) (h n
              (by omega)).supp)
  · have hGl : 0 ≤ G * lam ^ i := mul_nonneg hG (pow_nonneg (by linarith) _)
    have key : ∀ k ≤ n, Analysis.cnorm i (fun x ↦ ∑ i' ∈ Finset.range k, f i' x) ≤
        ENNReal.ofReal (k * (G * lam ^ i)) := by
      intro k hk
      induction k with
      | zero => simp only [Finset.range_zero, Finset.sum_empty]; exact cnorm_zero_fun_le i _
      | succ k ih =>
          have hfun : (fun x ↦ ∑ i' ∈ Finset.range (k + 1), f i' x) =
              fun x ↦ (∑ i' ∈ Finset.range k, f i' x) + f k x := by
            funext x; rw [Finset.sum_range_succ]
          rw [hfun]
          have h1 := ih (by omega)
          have h2 := (h k (by omega)).bound i hi
          have hsk : ContDiff ℝ ∞ (fun x ↦ ∑ i' ∈ Finset.range k, f i' x) :=
            ContDiff.sum fun i' hi' ↦
              hs i' (Finset.mem_range.mpr (by have := Finset.mem_range.mp hi'; omega))
          refine (cnorm_add_le_ofReal hsk (h k (by omega)).smooth
              (by positivity) hGl h1 h2).trans
            (le_of_eq ?_)
          congr 1; push_cast; ring
    simpa only [mul_assoc] using key n le_rfl

/-- For `j ≥ 1` the envelope scale is nonnegative and at most that of piece 1. -/
theorem envScale_le_envScale_one (p : LayerParams) {κ : ℝ} {B : Background}
    (R : RecipeKin κ p.M B)
    (t : ℝ) (hgr : 0 ≤ R.growth t) (hN1 : 1 ≤ p.N) (i : ℕ) (hi : 1 ≤ i) :
    0 ≤ envScale p R i t ∧ envScale p R i t ≤ envScale p R 1 t := by
  have hts : 0 ≤ p.thetaSeed := p.thetaSeed_pos.le
  unfold envScale
  have h1 : p.N ^ (-(2 * p.β * ((i : ℝ) - 1))) ≤ 1 := by
    apply Real.rpow_le_one_of_one_le_of_nonpos hN1
    have : (1 : ℝ) ≤ i := by exact_mod_cast hi
    nlinarith [p.β_pos]
  have h2 : p.N ^ (-(2 * p.β * (((1 : ℕ) : ℝ) - 1))) = 1 := by norm_num
  rw [h2, mul_one]
  exact ⟨by positivity, mul_le_of_le_one_right (by positivity) h1⟩

/-- The zero function is an envelope of any size `G ≥ 0`. -/
theorem envHyp_zero_of_nonneg {ℓ' G lam Nl : ℝ} {imax : ℕ} (hG : 0 ≤ G)
    (hlam1 : 1 ≤ lam)
    (hlamN : lam ≤ Nl) (hlamℓ : 1 ≤ lam * ℓ') : EnvHyp (fun _ : R2 ↦ (0 : ℝ)) ℓ' G lam Nl imax := by
  refine ⟨contDiff_const, ?_, hG, hlam1, hlamN, hlamℓ, fun i _ ↦ ?_⟩
  · have : tsupport (fun _ : R2 ↦ (0 : ℝ)) = ∅ := by rw [tsupport_eq_empty_iff]; rfl
    rw [this]; exact Set.empty_subset _
  · exact cnorm_zero_fun_le i _

/-- Above a threshold, the partial sum of the first `n ≤ j` pieces has no harmonic 0 and satisfies
envelope hypotheses on every harmonic, from `EnvBoundUpTo`. -/
theorem sumTo_envHyp (Pr : Profiles) (β Cg : ℝ) :
    ∃ Nthr : ℝ, ∀ (p : LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : Background} (R : RecipeKin κ p.M B) (K : S4Const) (Nprev : ℝ),
      GaugeHyp κ p B K Nprev Cg → S4Hyp R p K → AmpBound p R →
      ∀ (C₀ : ℝ) (j mtop : ℕ), EnvBoundUpTo Pr p R Nprev C₀ j mtop →
      ∀ n ≤ j, ∀ t ∈ Icc B.tIn B.τ,
        (∀ q : Fin 2, (Def46.sumTo (pieceFam Pr p R Nprev j) n).th.g 0 q t = (fun _ ↦ 0) ∧
          (Def46.sumTo (pieceFam Pr p R Nprev j) n).om.g 0 q t = (fun _ ↦ 0)) ∧
        ((Def46.sumTo (pieceFam Pr p R Nprev j) n).th.L ≤ 2 ^ n ∧
          (Def46.sumTo (pieceFam Pr p R Nprev j) n).om.L ≤ 2 ^ n) ∧
        ∀ (l : ℕ), 1 ≤ l → ∀ q : Fin 2,
          EnvHyp ((Def46.sumTo (pieceFam Pr p R Nprev j) n).th.g l q t) (p.gammaStar * p.ell)
            (n * (max 0 (C₀ * Real.log p.N ^ C₀) * envScale p R 1 t)) (p.N ^ (2 * p.β))
              (p.N * l) mtop ∧
          EnvHyp ((Def46.sumTo (pieceFam Pr p R Nprev j) n).om.g l q t) (p.gammaStar * p.ell)
            ((B.nu κ p.N * (n * (max 0 (C₀ * Real.log p.N ^ C₀) * envScale p R 1 t))) * l)
            (p.N ^ (2 * p.β)) (p.N * l) mtop := by
  obtain ⟨N₁, hEH⟩ := envHyp_of_envBoundUpTo Pr β Cg
  refine ⟨N₁, ?_⟩
  intro p hp hN κ B R K Nprev hG hS hA C₀ j mtop hEnv n hn t ht
  set Z := pieceFam Pr p R Nprev j
  set F : ℕ → Pres2 := fun i ↦ Z (i + 1)
  have hsumTo : Def46.sumTo Z n = Pres2.sum F n := rfl
  have hstab := pieceFam_stable Pr p R Nprev j
  have hFi : ∀ i, i + 1 ≤ j → F i = piece Pr p R Nprev (i + 1) := fun i hi ↦ (hstab (i + 1)).1 hi
  have hFz : ∀ i, j < i + 1 → F i = Pres2.zero := fun i hi ↦ (hstab (i + 1)).2 hi
  have hNpos : 0 < p.N := p.N_pos
  have hN1 : 1 ≤ p.N := le_trans (by have := Real.add_one_le_exp (1 : ℝ); linarith) hG.N_ge
  have hγ1 : 1 ≤ p.gammaStar := hG.one_le_gammaStar
  have hlam1 : 1 ≤ p.N ^ (2 * p.β) := Real.one_le_rpow hN1 (by linarith [p.β_pos])
  have hlamℓ : 1 ≤ p.N ^ (2 * p.β) * (p.gammaStar * p.ell) := by
    unfold LayerParams.ell
    rw [show p.N ^ (2 * p.β) * (p.gammaStar * p.N ^ (-(2 * p.β))) =
      p.gammaStar * (p.N ^ (2 * p.β) * p.N ^ (-(2 * p.β))) by ring, ← Real.rpow_add hNpos]
    norm_num; exact hγ1
  have hlamN : ∀ l : ℕ, 1 ≤ l → p.N ^ (2 * p.β) ≤ p.N * l := by
    intro l hl
    have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast hl
    calc p.N ^ (2 * p.β) ≤ p.N ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN1
          (by linarith [p.β_le])
      _ = p.N * 1 := by rw [Real.rpow_one, mul_one]
      _ ≤ p.N * l := by gcongr
  have hnu0 : 0 ≤ B.nu κ p.N := by unfold Background.nu; positivity
  obtain ⟨hgr0, -⟩ := hA t ht
  set Cp : ℝ := max 0 (C₀ * Real.log p.N ^ C₀)
  have hCp0 : 0 ≤ Cp := le_max_left _ _
  have hE1 : 0 ≤ envScale p R 1 t := (envScale_le_envScale_one p R t hgr0 hN1 1 le_rfl).1
  have hGth : ∀ i, 1 ≤ i → max 0 (C₀ * Real.log p.N ^ C₀ * envScale p R i t) ≤
      Cp * envScale p R 1 t := by
    intro i hi
    obtain ⟨hEi0, hEi⟩ := envScale_le_envScale_one p R t hgr0 hN1 i hi
    refine max_le (by positivity) ?_
    calc C₀ * Real.log p.N ^ C₀ * envScale p R i t ≤ Cp * envScale p R i t :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) hEi0
      _ ≤ Cp * envScale p R 1 t := mul_le_mul_of_nonneg_left hEi hCp0
  have hGom : ∀ i, 1 ≤ i → ∀ l : ℕ,
      max 0 (B.nu κ p.N * l * (C₀ * Real.log p.N ^ C₀ * envScale p R i t)) ≤
        B.nu κ p.N * (Cp * envScale p R 1 t) * l := by
    intro i hi l
    have h1 := hGth i hi
    refine max_le (by positivity) ?_
    calc B.nu κ p.N * l * (C₀ * Real.log p.N ^ C₀ * envScale p R i t)
        ≤ B.nu κ p.N * l * (Cp * envScale p R 1 t) :=
          mul_le_mul_of_nonneg_left ((le_max_right _ _).trans h1) (by positivity)
      _ = _ := by ring
  obtain ⟨hLth, hLom⟩ := piece_bands_auxLsum (F := F) (fun i ↦ by
      rcases le_or_gt (i + 1) j with h | h
      · rw [hFi i h]
        obtain ⟨h1, h2, -⟩ := piece_bands Pr p R Nprev (i + 1) (by omega)
        exact ⟨h1, h2⟩
      · rw [hFz i h]; exact ⟨Nat.zero_le _, Nat.zero_le _⟩) n
  refine ⟨fun q ↦ ⟨?_, ?_⟩, ⟨hLth, hLom⟩, fun l hl q ↦ ⟨?_, ?_⟩⟩
  · funext x
    rw [hsumTo, (pres2_sum_coef F 0 q t x n).1]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hij : i + 1 ≤ j := by have := Finset.mem_range.mp hi; omega
    unfold Analysis.Pres.coef
    rw [ite_eq_left (Nat.zero_le _), hFi i hij]
    obtain ⟨-, -, -, -, hz, -⟩ := piece_bands Pr p R Nprev (i + 1) (by omega)
    rw [hz q t]
  · funext x
    rw [hsumTo, (pres2_sum_coef F 0 q t x n).2]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hij : i + 1 ≤ j := by have := Finset.mem_range.mp hi; omega
    unfold Analysis.Pres.coef
    rw [ite_eq_left (Nat.zero_le _), hFi i hij]
    obtain ⟨-, -, -, -, -, hz, -⟩ := piece_bands Pr p R Nprev (i + 1) (by omega)
    rw [hz q t]
  · have hfun : (Def46.sumTo Z n).th.g l q t = fun x ↦ ∑ i ∈ Finset.range n,
        (F i).th.coef l q t x := by
      funext x; rw [hsumTo, (pres2_sum_coef F l q t x n).1]
    rw [hfun]
    refine envHyp_sum_range (fun i x ↦ (F i).th.coef l q t x) n (by positivity)
        hlam1 (hlamN l hl)
      hlamℓ fun i hi ↦ ?_
    have hij : i + 1 ≤ j := by omega
    have hcoef : (fun x ↦ (F i).th.coef l q t x) =
        if l ≤ (F i).th.L then (F i).th.g l q t else fun _ ↦ 0 := by
      funext x; unfold Analysis.Pres.coef; split_ifs <;> rfl
    rw [hcoef]
    split_ifs with hL
    · rw [hFi i hij]
      exact envHyp_mono_size
        (hEH p hp hN R K Nprev hG hS C₀ j mtop hEnv (i + 1) (by omega) hij t ht l hl q).1
          (hGth (i + 1) (by omega))
    · exact envHyp_zero_of_nonneg (by positivity) hlam1 (hlamN l hl) hlamℓ
  · have hfun : (Def46.sumTo Z n).om.g l q t = fun x ↦ ∑ i ∈ Finset.range n,
        (F i).om.coef l q t x := by
      funext x; rw [hsumTo, (pres2_sum_coef F l q t x n).2]
    rw [hfun]
    have key : EnvHyp (fun x ↦ ∑ i ∈ Finset.range n, (F i).om.coef l q t x) (p.gammaStar * p.ell)
        (n * (B.nu κ p.N * (Cp * envScale p R 1 t) * l)) (p.N ^ (2 * p.β)) (p.N * l) mtop := by
      refine envHyp_sum_range (fun i x ↦ (F i).om.coef l q t x) n
          (by positivity) hlam1
        (hlamN l hl) hlamℓ fun i hi ↦ ?_
      have hij : i + 1 ≤ j := by omega
      have hcoef : (fun x ↦ (F i).om.coef l q t x) =
          if l ≤ (F i).om.L then (F i).om.g l q t else fun _ ↦ 0 := by
        funext x; unfold Analysis.Pres.coef; split_ifs <;> rfl
      rw [hcoef]
      split_ifs with hL
      · rw [hFi i hij]
        exact envHyp_mono_size
          (hEH p hp hN R K Nprev hG hS C₀ j mtop hEnv (i + 1) (by omega) hij t ht l hl q).2
          (hGom (i + 1) (by omega) l)
      · exact envHyp_zero_of_nonneg (by positivity) hlam1 (hlamN l hl) hlamℓ
    have heq : (n : ℝ) * (B.nu κ p.N * (Cp * envScale p R 1 t) * l) =
        B.nu κ p.N * (n * (Cp * envScale p R 1 t)) * l := by ring
    rw [heq] at key
    exact key

/-- Quadratic row of the temperature error. Above a threshold, under the envelope bounds of the
first `j` pieces, the coefficients of `FtTh_quad`, the oscillating harmonics of the self interaction
of the layer, are at most `C (log N) ^ C envScale_j N ^ (2βm) N ^ (-1 + 3β)` in `C^m`. -/
theorem cnorm_ftTh_quad_le (Pr : Profiles) (β Cg : ℝ) :
    ∃ Nthr : ℝ, ∀ (m j : ℕ), 1 ≤ j → ∀ C₀ : ℝ, ∃ C : ℝ, ∀ (p : LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : Background} (R : RecipeKin κ p.M B) (K : S4Const) (Nprev : ℝ),
      GaugeHyp κ p B K Nprev Cg → S4Hyp R p K → AmpBound p R →
      EnvBoundUpTo Pr p R Nprev C₀ j (m + 2 * p.M + 3) →
      ∀ t ∈ Icc B.tIn B.τ, ∀ (l : ℕ) (s : Fin 2),
        Analysis.cnorm m ((Def46.FtTh_quad R p.N (pieceFam Pr p R Nprev j) j).g l s t) ≤
          ENNReal.ofReal (C * Real.log p.N ^ C * envScale p R j t * lamPow p m *
            p.N ^ (-1 + 3 * p.β)) := by
  by_cases hβ : 0 < β
  swap
  · exact ⟨0, fun m j _ C₀ ↦ ⟨0, fun p hp ↦ absurd (hp ▸ p.β_pos) hβ⟩⟩
  set Mβ : ℕ := Nat.ceil (1 / β ^ 2) with hMβ
  clear_value Mβ
  obtain ⟨N1, hN1⟩ := phaseHyp_of_gaugeHyp β Cg
  obtain ⟨N2, hN2⟩ := envHyp_of_envBoundUpTo Pr β Cg
  obtain ⟨N3, hN3⟩ := sumTo_envHyp Pr β Cg
  refine ⟨max N1 (max N2 N3), fun m j hj C₀ ↦ ?_⟩
  obtain ⟨Cq, hCq, eq, hq⟩ := exists_cnorm_quad_pres_le m Mβ (2 ^ j)
  set A₀ : ℝ := 4 * Cq * 2 ^ eq * ((2 : ℝ) ^ j + 1) ^ 3 * j * C₀ ^ 2 with hA₀
  set a₀ : ℝ := 2 * |C₀| + |Cg| * ((eq : ℝ) + 1) with ha₀
  clear_value A₀ a₀
  refine ⟨max A₀ a₀, ?_⟩
  intro p hpβ hpN κ B R K Nprev hG hH hA hE t ht l s
  have hpN1 : N1 ≤ p.N := le_trans (le_max_left _ _) hpN
  have hpN2 : N2 ≤ p.N := le_trans ((le_max_left _ _).trans (le_max_right _ _)) hpN
  have hpN3 : N3 ≤ p.N := le_trans ((le_max_right _ _).trans (le_max_right _ _)) hpN
  have hpM : p.M = Mβ := by simp only [LayerParams.M, hpβ, hMβ]
  have hNe : Real.exp 1 ≤ p.N := hG.N_ge
  have hNpos : 0 < p.N := lt_of_lt_of_le (Real.exp_pos 1) hNe
  have hN0 : p.N ≠ 0 := hNpos.ne'
  have hN1' : 1 ≤ p.N := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hlog1 : 1 ≤ Real.log p.N := (Real.le_log_iff_exp_le hNpos).2 hNe
  have hlog0 : 0 ≤ Real.log p.N := by linarith
  have hg1 : 1 ≤ p.gauge Cg := K.P_one.trans hG.P
  have hg0 : 0 ≤ p.gauge Cg := by linarith
  have hgpow : ∀ k : ℕ, p.gauge Cg ^ k ≤ Real.log p.N ^ (|Cg| * k) := p.gauge_pow_le hlog1
  have hP : PhaseHyp (R.X t) p.M p.gammaStar K.CX (p.gammaStar * p.ell) :=
    hN1 p hpβ hpN1 R K Nprev hG hH t ht
  have hγ1 := hP.one_le_γ
  have hCX0 := hP.CX_pos
  have hZj : pieceFam Pr p R Nprev j j = piece Pr p R Nprev j :=
    (pieceFam_stable Pr p R Nprev j j).1 le_rfl
  have hE' : EnvBoundUpTo Pr p R Nprev C₀ j (m + 2 * p.M + 2) := fun i hi hij m' hm' ↦
      hE i hi hij m' (by omega)
  set Cp : ℝ := max 0 (C₀ * Real.log p.N ^ C₀) with hCp
  clear_value Cp
  have hCp0 : 0 ≤ Cp := by rw [hCp]; exact le_max_left _ _
  have hgr0 : 0 ≤ R.growth t := (hA t ht).1
  have henv0 : ∀ i, 1 ≤ i → 0 ≤ envScale p R i t :=
    fun i hi ↦ (envScale_le_envScale_one p R t hgr0 hN1' i hi).1
  have hν0 : 0 ≤ B.nu κ p.N := by unfold Background.nu; positivity
  obtain ⟨hS0, ⟨hSLth, -⟩, hSE⟩ :=
    hN3 p hpβ hpN3 R K Nprev hG hH hA C₀ j (m + 2 * p.M + 2) hE' j le_rfl t ht
  obtain ⟨hS0', ⟨-, hSLom'⟩, hSE'⟩ :=
    hN3 p hpβ hpN3 R K Nprev hG hH hA C₀ j (m + 2 * p.M + 2) hE' (j - 1) (Nat.sub_le j 1) t ht
  obtain ⟨hLjth, hLjom, -, -, hZ0th, hZ0om, -⟩ := piece_bands Pr p R Nprev j hj
  have h2j : (2 : ℕ) ^ (j - 1) ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) (Nat.sub_le j 1)
  set G1a : ℝ := B.nu κ p.N * (Cp * envScale p R j t) with hG1a
  set G2a : ℝ := j * (Cp * envScale p R 1 t) with hG2a
  set G1b : ℝ := B.nu κ p.N * ((((j - 1 : ℕ) : ℝ)) * (Cp * envScale p R 1 t)) with hG1b
  set G2b : ℝ := max 0 (C₀ * Real.log p.N ^ C₀ * envScale p R j t) with hG2b
  clear_value G1a G2a G1b G2b
  have hG1a0 : 0 ≤ G1a := by rw [hG1a]; have := henv0 j hj; positivity
  have hG2a0 : 0 ≤ G2a := by rw [hG2a]; have := henv0 1 le_rfl; positivity
  have hG1b0 : 0 ≤ G1b := by rw [hG1b]; have := henv0 1 le_rfl; positivity
  have hG2b0 : 0 ≤ G2b := by rw [hG2b]; exact le_max_left _ _
  have hEPa : ∀ l' : ℕ, 1 ≤ l' → l' ≤ (pieceFam Pr p R Nprev j j).om.L → ∀ q : Fin 2,
      EnvHyp ((pieceFam Pr p R Nprev j j).om.g l' q t) (p.gammaStar * p.ell) (G1a * l')
        (p.N ^ (2 * p.β)) (p.N * l') (m + 2 * Mβ + 2) := by
    intro l' hl' _ q
    rw [hZj, ← hpM]
    refine envHyp_mono_size
        (hN2 p hpβ hpN2 R K Nprev hG hH C₀ j (m + 2 * p.M + 2) hE' j hj le_rfl t ht l' hl' q).2 ?_
    rw [hG1a]
    refine max_le (by have := henv0 j hj; positivity) ?_
    have h1 : C₀ * Real.log p.N ^ C₀ * envScale p R j t ≤ Cp * envScale p R j t :=
      mul_le_mul_of_nonneg_right (by rw [hCp]; exact le_max_right _ _) (henv0 j hj)
    calc B.nu κ p.N * l' * (C₀ * Real.log p.N ^ C₀ * envScale p R j t)
        ≤ B.nu κ p.N * l' * (Cp * envScale p R j t) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = _ := by ring
  have hEQa : ∀ l' : ℕ, 1 ≤ l' → l' ≤ (Def46.sumTo (pieceFam Pr p R Nprev j) j).th.L → ∀ q : Fin 2,
      EnvHyp ((Def46.sumTo (pieceFam Pr p R Nprev j) j).th.g l' q t) (p.gammaStar * p.ell) G2a
        (p.N ^ (2 * p.β)) (p.N * l') (m + 2 * Mβ + 2) := by
    intro l' hl' _ q
    rw [← hpM, hG2a, hCp]
    exact (hSE l' hl' q).1
  have hEPb : ∀ l' : ℕ, 1 ≤ l' → l' ≤ (Def46.sumTo (pieceFam Pr p R Nprev j) (j - 1)).om.L →
      ∀ q : Fin 2,
      EnvHyp ((Def46.sumTo (pieceFam Pr p R Nprev j) (j - 1)).om.g l' q t) (p.gammaStar * p.ell)
        (G1b * l') (p.N ^ (2 * p.β)) (p.N * l')
        (m + 2 * Mβ + 2) := by
    intro l' hl' _ q
    rw [← hpM, hG1b, hCp]
    exact (hSE' l' hl' q).2
  have hEQb : ∀ l' : ℕ, 1 ≤ l' → l' ≤ (pieceFam Pr p R Nprev j j).th.L → ∀ q : Fin 2,
      EnvHyp ((pieceFam Pr p R Nprev j j).th.g l' q t) (p.gammaStar * p.ell) G2b (p.N ^ (2 * p.β))
        (p.N * l') (m + 2 * Mβ + 2) := by
    intro l' hl' _ q
    rw [hZj, ← hpM, hG2b]
    exact (hN2 p hpβ hpN2 R K Nprev hG hH C₀ j (m + 2 * p.M + 2) hE' j hj le_rfl t ht l' hl' q).1
  have hPa := hq R.X t p.gammaStar K.CX (p.gammaStar * p.ell) (hpM ▸ hP) p.N hN1'
      (pieceFam Pr p R Nprev j j).om (Def46.sumTo (pieceFam Pr p R Nprev j) j).th
    G1a G2a (p.N ^ (2 * p.β)) hG1a0 hG2a0 (by rw [hZj]; exact hLjom) hSLth
    (fun q ↦ by rw [hZj]; exact hZ0om q t) (fun q ↦ (hS0 q).1) hEPa hEQa l s
  have hPb := hq R.X t p.gammaStar K.CX (p.gammaStar * p.ell) (hpM ▸ hP) p.N hN1'
      (Def46.sumTo (pieceFam Pr p R Nprev j) (j - 1)).om (pieceFam Pr p R Nprev j j).th
    G1b G2b (p.N ^ (2 * p.β)) hG1b0 hG2b0 (hSLom'.trans h2j) (by rw [hZj]; exact hLjth)
    (fun q ↦ (hS0' q).2) (fun q ↦ by rw [hZj]; exact hZ0th q t) hEPb hEQb l s
  set D1 := Analysis.Pres.dot (fun q ↦ uMpres Mβ R.X p.N (pieceFam Pr p R Nprev j j).om q) (fun q ↦
      presGrad R.X p.N q (Def46.sumTo (pieceFam Pr p R Nprev j) j).th) with hD1
  set D2 := Analysis.Pres.dot (fun q ↦
      uMpres Mβ R.X p.N (Def46.sumTo (pieceFam Pr p R Nprev j) (j - 1)).om q) (fun q ↦
      presGrad R.X p.N q (pieceFam Pr p R Nprev j j).th) with hD2
  have hquad : Def46.FtTh_quad R p.N (pieceFam Pr p R Nprev j) j =
      Analysis.Pres.Ppos (Analysis.Pres.add D1 D2) := by
    rw [hD1, hD2, ← hpM]; rfl
  set Bq : ℝ := Cq * (p.gammaStar + K.CX) ^ eq with hBq
  clear_value Bq
  have hBq0 : 0 ≤ Bq := by rw [hBq]; positivity
  set Ta : ℝ :=
    Bq * (G1a * G2a * (((2 : ℕ) ^ j : ℕ) + 1 : ℝ) ^ 3 / p.N * (p.N ^ (2 * p.β)) ^ (m + 1)) with hTa
  set Tb : ℝ :=
    Bq * (G1b * G2b * (((2 : ℕ) ^ j : ℕ) + 1 : ℝ) ^ 3 / p.N * (p.N ^ (2 * p.β)) ^ (m + 1)) with hTb
  clear_value Ta Tb
  have hTa0 : 0 ≤ Ta := by rw [hTa]; positivity
  have hTb0 : 0 ≤ Tb := by rw [hTb]; positivity
  have hDa : ContDiff ℝ ∞ (D1.g l s t) ∧ Analysis.cnorm m (D1.g l s t) ≤ ENNReal.ofReal Ta := hPa
  have hDb : ContDiff ℝ ∞ (D2.g l s t) ∧ Analysis.cnorm m (D2.g l s t) ≤ ENNReal.ofReal Tb := hPb
  have hcoef : ∀ (D : Analysis.Pres) (T : ℝ), 0 ≤ T →
      (ContDiff ℝ ∞ (D.g l s t) ∧ Analysis.cnorm m (D.g l s t) ≤ ENNReal.ofReal T) →
      ContDiff ℝ ∞ (fun x ↦ D.coef l s t x) ∧ Analysis.cnorm m (fun x ↦ D.coef l s t x) ≤
        ENNReal.ofReal T := by
    intro D T _ h
    by_cases hL : l ≤ D.L
    · have : (fun x ↦ D.coef l s t x) = D.g l s t := by funext x; simp [Analysis.Pres.coef, hL]
      rw [this]; exact h
    · have : (fun x ↦ D.coef l s t x) = fun _ ↦ 0 := by funext x; simp [Analysis.Pres.coef, hL]
      rw [this]; exact ⟨contDiff_const, cnorm_zero_fun_le m _⟩
  obtain ⟨hc1s, hc1b⟩ := hcoef D1 Ta hTa0 hDa
  obtain ⟨hc2s, hc2b⟩ := hcoef D2 Tb hTb0 hDb
  rcases Nat.eq_zero_or_pos l with rfl | hl1
  · have e : (Def46.FtTh_quad R p.N (pieceFam Pr p R Nprev j) j).g 0 s t = fun _ ↦ 0 := by rfl
    rw [e]; exact cnorm_zero_fun_le m _
  have e : (Def46.FtTh_quad R p.N (pieceFam Pr p R Nprev j) j).g l s t = fun x ↦
      D1.coef l s t x + D2.coef l s t x := by
    funext x
    rw [hquad]
    change (if l = 0 then (0 : ℝ) else (Analysis.Pres.add D1 D2).g l s t x) = _
    rw [ite_eq_right (by omega)]
    rfl
  rw [e]
  refine (cnorm_add_le_ofReal hc1s hc2s hTa0 hTb0 hc1b hc2b).trans
      (ENNReal.ofReal_le_ofReal ?_)
  have henvj := henv0 j hj
  have henv1 : envScale p R 1 t ≤ 2 * p.N ^ (-1 + p.β) := by
    have h := (hA t ht).2
    unfold envScale; unfold LayerParams.thetaPark at h
    norm_num
    exact h
  have henv10 := henv0 1 le_rfl
  have hCple : Cp ≤ |C₀| * Real.log p.N ^ |C₀| := by
    rw [hCp]
    refine max_le (by positivity) ?_
    rcases le_or_gt 0 C₀ with hc | hc
    · rw [abs_of_nonneg hc]
    · have h1 : C₀ * Real.log p.N ^ C₀ ≤
          0 := mul_nonpos_of_nonpos_of_nonneg hc.le (Real.rpow_nonneg hlog0 _)
      have h2 : 0 ≤ |C₀| * Real.log p.N ^ |C₀| := by positivity
      linarith
  have hG2ble : G2b ≤ Cp * envScale p R j t := by
    rw [hG2b]
    refine max_le (by positivity) ?_
    exact mul_le_mul_of_nonneg_right (by rw [hCp]; exact le_max_right _ _) henvj
  have hνN : B.nu κ p.N / p.N ≤ p.gauge Cg := by
    have eν : B.nu κ p.N / p.N = Real.sqrt (κ / B.Aflat) := by unfold Background.nu; field_simp
    rw [eν]
    obtain ⟨hk0, hk1, -⟩ := hG.kappa
    have hA1 := hG.Aflat.1
    have h1 : κ / B.Aflat ≤ p.gauge Cg := (div_le_self hk0.le hA1).trans hk1
    calc Real.sqrt (κ / B.Aflat) ≤ Real.sqrt (p.gauge Cg) := Real.sqrt_le_sqrt h1
      _ ≤ p.gauge Cg := (Real.sqrt_le_left hg0).mpr (le_self_pow₀ hg1 two_ne_zero)
  have hjm1 : (((j - 1 : ℕ)) : ℝ) ≤ j := by exact_mod_cast Nat.sub_le j 1
  have hprodA : G1a * G2a ≤ B.nu κ p.N * (j * Cp ^ 2 * envScale p R 1 t * envScale p R j t) := by
    rw [hG1a, hG2a]; apply le_of_eq; ring
  have hprodB : G1b * G2b ≤ B.nu κ p.N * (j * Cp ^ 2 * envScale p R 1 t * envScale p R j t) := by
    rw [hG1b]
    calc B.nu κ p.N * ((((j - 1 : ℕ)) : ℝ) * (Cp * envScale p R 1 t)) * G2b
        ≤ B.nu κ p.N * ((j : ℝ) * (Cp * envScale p R 1 t)) * (Cp * envScale p R j t) := by
          apply mul_le_mul _ hG2ble hG2b0 (by positivity)
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hjm1 (by positivity)) hν0
      _ = _ := by ring
  have hlamm : (p.N ^ (2 * p.β)) ^ (m + 1) = lamPow p m * p.N ^ (2 * p.β) := by
    rw [pow_succ, lamPow, ← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]
  have hF2 : (p.gammaStar + K.CX) ^ eq ≤ 2 ^ eq * p.gauge Cg ^ eq := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) (by linarith [hG.gammaStar, hG.CX]) _
  have hBqle : Bq ≤ Cq * (2 ^ eq * p.gauge Cg ^ eq) := by
    rw [hBq]; exact mul_le_mul_of_nonneg_left hF2 hCq
  have hlp : 0 ≤ lamPow p m := Real.rpow_nonneg hNpos.le _
  have hT : ∀ (Ga Gb : ℝ), 0 ≤ Ga * Gb →
      Ga * Gb ≤ B.nu κ p.N * (j * Cp ^ 2 * envScale p R 1 t * envScale p R j t) →
      Bq * (Ga * Gb * (((2 : ℕ) ^ j : ℕ) + 1 : ℝ) ^ 3 / p.N * (p.N ^ (2 * p.β)) ^ (m + 1)) ≤
        (Cq * 2 ^ eq * ((2 : ℝ) ^ j + 1) ^ 3 * j * 2) * p.gauge Cg ^ (eq + 1) * Cp ^ 2 *
          (envScale p R j t * lamPow p m * (p.N ^ (-1 + p.β) * p.N ^ (2 * p.β))) := by
    intro Ga Gb hG0 hGle
    have h1 : Ga * Gb * (((2 : ℕ) ^ j : ℕ) + 1 : ℝ) ^ 3 / p.N ≤
        (B.nu κ p.N / p.N) * (j * Cp ^ 2 * envScale p R 1 t * envScale p R j t) *
          ((2 : ℝ) ^ j + 1) ^ 3 := by
      push_cast
      rw [div_eq_mul_inv, div_eq_mul_inv]
      have : 0 ≤ ((2 : ℝ) ^ j + 1) ^ 3 * p.N⁻¹ := by positivity
      calc Ga * Gb * ((2 : ℝ) ^ j + 1) ^ 3 * p.N⁻¹ =
            (Ga * Gb) * (((2 : ℝ) ^ j + 1) ^ 3 * p.N⁻¹) := by ring
        _ ≤ (B.nu κ p.N * (j * Cp ^ 2 * envScale p R 1 t * envScale p R j t)) *
            (((2 : ℝ) ^ j + 1) ^ 3 * p.N⁻¹) :=
            mul_le_mul_of_nonneg_right hGle this
        _ = _ := by ring
    have h2 : (B.nu κ p.N / p.N) * (j * Cp ^ 2 * envScale p R 1 t * envScale p R j t) *
        ((2 : ℝ) ^ j + 1) ^ 3 ≤
        p.gauge Cg * (j * Cp ^ 2 * (2 * p.N ^ (-1 + p.β)) * envScale p R j t) *
          ((2 : ℝ) ^ j + 1) ^ 3 := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      apply mul_le_mul hνN _ (by positivity) hg0
      apply mul_le_mul_of_nonneg_right _ henvj
      exact mul_le_mul_of_nonneg_left henv1 (by positivity)
    rw [hlamm]
    calc Bq * (Ga * Gb * (((2 : ℕ) ^ j : ℕ) + 1 : ℝ) ^ 3 / p.N * (lamPow p m * p.N ^ (2 * p.β)))
        = Bq * (Ga * Gb * (((2 : ℕ) ^ j : ℕ) + 1 : ℝ) ^ 3 / p.N) *
          (lamPow p m * p.N ^ (2 * p.β)) := by ring
      _ ≤ (Cq * (2 ^ eq * p.gauge Cg ^ eq)) *
          (p.gauge Cg * (j * Cp ^ 2 * (2 * p.N ^ (-1 + p.β)) * envScale p R j t) *
            ((2 : ℝ) ^ j + 1) ^ 3) *
          (lamPow p m * p.N ^ (2 * p.β)) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact mul_le_mul hBqle (h1.trans h2) (by positivity) (by positivity)
      _ = _ := by ring
  have hTa' := hT G1a G2a (by positivity) hprodA
  have hTb' := hT G1b G2b (by positivity) hprodB
  rw [hTa, hTb]
  refine (add_le_add hTa' hTb').trans ?_
  have hNexp : p.N ^ (-1 + p.β) * p.N ^ (2 * p.β) = p.N ^ (-1 + 3 * p.β) := by
    rw [← Real.rpow_add hNpos]; congr 1; ring
  rw [hNexp]
  have hCp2 : Cp ^ 2 ≤ C₀ ^ 2 * Real.log p.N ^ (2 * |C₀|) := by
    calc Cp ^ 2 ≤ (|C₀| * Real.log p.N ^ |C₀|) ^ 2 := pow_le_pow_left₀ hCp0 hCple 2
      _ = C₀ ^ 2 * Real.log p.N ^ (2 * |C₀|) := by
          rw [mul_pow, sq_abs, ← Real.rpow_natCast (Real.log p.N ^ |C₀|) 2, ← Real.rpow_mul hlog0]
          congr 1; congr 1; push_cast; ring
  have hgp := hgpow (eq + 1)
  have hX0 : 0 ≤ envScale p R j t * lamPow p m * p.N ^ (-1 + 3 * p.β) := by positivity
  have hA00 : 0 ≤ A₀ := by rw [hA₀]; positivity
  have hLa : p.gauge Cg ^ (eq + 1) * (C₀ ^ 2 * Real.log p.N ^ (2 * |C₀|)) ≤
      C₀ ^ 2 * Real.log p.N ^ a₀ := by
    calc p.gauge Cg ^ (eq + 1) * (C₀ ^ 2 * Real.log p.N ^ (2 * |C₀|))
        ≤ Real.log p.N ^ (|Cg| * ((eq + 1 : ℕ) : ℝ)) * (C₀ ^ 2 * Real.log p.N ^ (2 * |C₀|)) :=
          mul_le_mul_of_nonneg_right hgp (by positivity)
      _ = C₀ ^ 2 * (Real.log p.N ^ (|Cg| * ((eq + 1 : ℕ) : ℝ)) * Real.log p.N ^ (2 * |C₀|)) := by
        ring
      _ = C₀ ^ 2 * Real.log p.N ^ a₀ := by
          rw [← Real.rpow_add (by linarith), ha₀]; congr 1; congr 1; push_cast; ring
  have haC : Real.log p.N ^ a₀ ≤ Real.log p.N ^ (max A₀ a₀) :=
    Real.rpow_le_rpow_of_exponent_le hlog1 (le_max_right _ _)
  have hA0C : A₀ ≤ max A₀ a₀ := le_max_left _ _
  set Q0 : ℝ := Cq * 2 ^ eq * ((2 : ℝ) ^ j + 1) ^ 3 * j * 2 with hQ0
  have hQA : Q0 * C₀ ^ 2 * 2 = A₀ := by rw [hQ0, hA₀]; ring
  calc Q0 * p.gauge Cg ^ (eq + 1) * Cp ^ 2 *
        (envScale p R j t * lamPow p m * p.N ^ (-1 + 3 * p.β)) +
        Q0 * p.gauge Cg ^ (eq + 1) * Cp ^ 2 * (envScale p R j t * lamPow p m * p.N ^ (-1 + 3 * p.β))
      = (Q0 * 2) * (p.gauge Cg ^ (eq + 1) * Cp ^ 2) *
        (envScale p R j t * lamPow p m * p.N ^ (-1 + 3 * p.β)) := by ring
    _ ≤ (Q0 * 2) * (C₀ ^ 2 * Real.log p.N ^ a₀) *
        (envScale p R j t * lamPow p m * p.N ^ (-1 + 3 * p.β)) := by
        apply mul_le_mul_of_nonneg_right _ hX0
        apply mul_le_mul_of_nonneg_left _ (by rw [hQ0]; positivity)
        exact (mul_le_mul_of_nonneg_left hCp2 (by positivity)).trans hLa
    _ = A₀ * Real.log p.N ^ a₀ * (envScale p R j t * lamPow p m * p.N ^ (-1 + 3 * p.β)) := by
      rw [← hQA]; ring
    _ ≤ (max A₀ a₀) * Real.log p.N ^ (max A₀ a₀) *
        (envScale p R j t * lamPow p m * p.N ^ (-1 + 3 * p.β)) := by
        apply mul_le_mul_of_nonneg_right _ hX0
        exact mul_le_mul hA0C haC (Real.rpow_nonneg hlog0 _) (le_trans hA00 hA0C)
    _ = _ := by ring

/-- On the ball of radius 2 the derivatives of a polynomial of degree `M` with coefficients at most
`A` are at most an explicit constant times `A`. -/
theorem abs_deriv_poly_le {M : ℕ} (G : Analysis.Poly M) (A : ℝ) (hA : 0 ≤ A)
    (hG : ∀ ij : Analysis.Idx M, |G ij| ≤ A)
    (w : List (Fin 2)) (x : R2) (hx : ‖x‖ ≤ 2) :
    |iteratedPartialDeriv w (Analysis.Poly.eval G) x| ≤
      ((M : ℝ) + 1) ^ 2 * (A * ((M : ℝ) + 1) ^ (M + 2) * ((M : ℝ) + 1) ^ (M + 2) * 2 ^ M) := by
  obtain ⟨hs, hvan⟩ := poly_eval_high_deriv_eq_zero G
  set K : ℝ := A * ((M : ℝ) + 1) ^ (M + 2) * ((M : ℝ) + 1) ^ (M + 2) * 2 ^ M with hK
  rcases Nat.lt_or_ge M w.length with hbig | hsmall
  · rw [hvan w hbig]; simp only [abs_zero]; positivity
  have hrepr : Analysis.Poly.eval G = fun y ↦ ∑ ij : Analysis.Idx M,
      (G ij / ((Nat.factorial ij.1.1 : ℝ) * (Nat.factorial ij.1.2 : ℝ))) *
        Analysis.monom ij.1.1 ij.1.2 y := by
    funext y; unfold Analysis.Poly.eval Analysis.monom
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [Analysis.iterPartial_eq_mixedPartial (hs.of_le (by exact_mod_cast le_top)) w le_rfl, hrepr,
    mixedPartial_sum_monom_idx]
  have hcnt := PDE.count_zero_add_count_one w
  set p := w.count 0
  set q := w.count 1
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hterm : ∀ ij : Analysis.Idx M,
      |G ij / ((Nat.factorial ij.1.1 : ℝ) * (Nat.factorial ij.1.2 : ℝ)) *
      (((ij.1.1 : ℕ).descFactorial p : ℝ) * ((ij.1.2 : ℕ).descFactorial q : ℝ)) *
      Analysis.monom (ij.1.1 - p) (ij.1.2 - q) x| ≤ K := by
    intro ij
    have hiM : (ij.1.1 : ℕ) ≤ M := by have := ij.2; omega
    have hjM : (ij.1.2 : ℕ) ≤ M := by have := ij.2; omega
    have hfac : (1 : ℝ) ≤ (Nat.factorial ij.1.1 : ℝ) * (Nat.factorial ij.1.2 : ℝ) := by
      have h1 : (1 : ℝ) ≤ Nat.factorial ij.1.1 := by exact_mod_cast Nat.factorial_pos _
      have h2 : (1 : ℝ) ≤ Nat.factorial ij.1.2 := by exact_mod_cast Nat.factorial_pos _
      nlinarith
    have hc : |G ij / ((Nat.factorial ij.1.1 : ℝ) * (Nat.factorial ij.1.2 : ℝ))| ≤ A := by
      rw [abs_div, abs_of_pos (lt_of_lt_of_le zero_lt_one hfac)]
      exact (div_le_self (abs_nonneg _) hfac).trans (hG ij)
    have hd1 := descFactorial_le_succ_pow M ij.1.1 p hiM (by omega)
    have hd2 := descFactorial_le_succ_pow M ij.1.2 q hjM (by omega)
    have hdM : (ij.1.1 - p) + (ij.1.2 - q) ≤ M := by omega
    have hmon : |Analysis.monom (ij.1.1 - p) (ij.1.2 - q) x| ≤ 2 ^ M := by
      refine (abs_monom_le_norm_pow _ _ x).trans ?_
      calc ‖x‖ ^ ((ij.1.1 - p) + (ij.1.2 - q)) ≤ (2 : ℝ) ^ ((ij.1.1 - p) + (ij.1.2 - q)) :=
            pow_le_pow_left₀ (norm_nonneg _) hx _
        _ ≤ 2 ^ M := pow_le_pow_right₀ (by norm_num) hdM
    rw [abs_mul, abs_mul, abs_mul, Nat.abs_cast, Nat.abs_cast]
    calc |G ij / ((Nat.factorial ij.1.1 : ℝ) * (Nat.factorial ij.1.2 : ℝ))| *
          ((((ij.1.1 : ℕ).descFactorial p : ℕ) : ℝ) * (((ij.1.2 : ℕ).descFactorial q : ℕ) : ℝ)) *
          |Analysis.monom (ij.1.1 - p) (ij.1.2 - q) x|
        ≤ A * (((M : ℝ) + 1) ^ (M + 2) * ((M : ℝ) + 1) ^ (M + 2)) * 2 ^ M := by gcongr
      _ = K := by rw [hK]; ring
  have hcard : (Fintype.card (Analysis.Idx M) : ℝ) ≤ ((M : ℝ) + 1) ^ 2 := by
    have h1 : Fintype.card (Analysis.Idx M) ≤ (M + 1) ^ 2 := by
      calc Fintype.card (Analysis.Idx M) ≤ Fintype.card (Fin (M + 1) × Fin (M + 1)) :=
            Fintype.card_subtype_le _
        _ = (M + 1) ^ 2 := by simp [pow_two]
    exact_mod_cast h1
  calc ∑ ij : Analysis.Idx M, |G ij / ((Nat.factorial ij.1.1 : ℝ) * (Nat.factorial ij.1.2 : ℝ)) *
      (((ij.1.1 : ℕ).descFactorial p : ℝ) * ((ij.1.2 : ℕ).descFactorial q : ℝ)) *
      Analysis.monom (ij.1.1 - p) (ij.1.2 - q) x|
      ≤ ∑ _ : Analysis.Idx M, K := Finset.sum_le_sum fun ij _ ↦ hterm ij
    _ = Fintype.card (Analysis.Idx M) * K := by simp
    _ ≤ ((M : ℝ) + 1) ^ 2 * K := by gcongr

/-- The gradient of the degree `M` Taylor polynomial of the background vorticity is smooth with
derivatives at most an explicit constant on the ball of radius 2, from the Taylor bounds of the
velocity. -/
private theorem cnorm_ftOm_taylor_le_auxOm {B : Background} (hwf : B.WellFormed) {P : ℝ}
    (hP1 : 1 ≤ P) (M m0 : ℕ)
    (hU : ∀ t ∈ Icc B.tIn B.τ, ∀ (i : Fin 2), ∀ k ≤ m0 + 2 + (M + 1) * (2 * M + 2),
      Analysis.cnormOn (Metric.ball (0 : R2) 2) k (fun x ↦ B.U t x i) ≤
        ENNReal.ofReal (P ^ (k + 1)))
    (t : ℝ) (ht : t ∈ Icc B.tIn B.τ) (i : Fin 2) :
    ContDiff ℝ (⊤ : ℕ∞) (pd i (B.PMOm M t)) ∧
    ∀ (v : List (Fin 2)) (x : R2), ‖x‖ ≤ 2 →
      |iteratedPartialDeriv v (pd i (B.PMOm M t)) x| ≤
        ((M : ℝ) + 1) ^ 2 * ((2 * P ^ (M + 2)) * ((M : ℝ) + 1) ^ (M + 2) *
          ((M : ℝ) + 1) ^ (M + 2) * 2 ^ M) := by
  set G := Analysis.jet M (B.Om t) with hGdef
  have hOm : B.PMOm M t = Analysis.Poly.eval G := by
    change Analysis.taylorTrunc M (B.Om t) = _; rw [hGdef, Analysis.D3_1_eval_jet]
  obtain ⟨hs, -⟩ := poly_eval_high_deriv_eq_zero G
  rw [hOm]
  refine ⟨contDiff_top_iteratedPartialDeriv hs [i], fun v x hx ↦ ?_⟩
  rw [iteratedPartialDeriv_pd i _ v]
  refine abs_deriv_poly_le G (2 * P ^ (M + 2)) (by positivity) (fun ij ↦ ?_)
      (v ++ [i]) x hx
  have hUs : ∀ k : Fin 2, ContDiff ℝ (⊤ : ℕ∞) (fun y ↦ B.U t y k) := fun k ↦
    contDiff_infty.mpr fun n ↦ contDiff_U_component B hwf t ht k n
  have hOmf : B.Om t = fun x ↦
      pd 0 (fun y ↦ B.U t y 1) x + (-1 : ℝ) * pd 1 (fun y ↦ B.U t y 0) x := by
    funext x; rw [hwf.Om_eq t ht x]; simp [curl2]; ring
  change |Analysis.mixedPartial ij.1.1 ij.1.2 (B.Om t) 0| ≤ 2 * P ^ (M + 2)
  have hab : (ij.1.1 : ℕ) + ij.1.2 ≤ M := ij.2
  unfold Analysis.mixedPartial
  set w := List.replicate (ij.1.1 : ℕ) (0 : Fin 2) ++ List.replicate (ij.1.2 : ℕ) 1 with hw
  have hwl : w.length = (ij.1.1 : ℕ) + ij.1.2 := by simp [hw]
  have hp0 : ContDiff ℝ (⊤ : ℕ∞) (pd 0 (fun y ↦ B.U t y 1)) :=
    contDiff_top_iteratedPartialDeriv (hUs 1) [0]
  have hp1 : ContDiff ℝ (⊤ : ℕ∞) (pd 1 (fun y ↦ B.U t y 0)) :=
    contDiff_top_iteratedPartialDeriv (hUs 0) [1]
  rw [hOmf, Analysis.iterPartial_add (hp0.of_le (by exact_mod_cast le_top))
    ((contDiff_const.mul hp1).of_le (by exact_mod_cast le_top)) w le_rfl]
  simp only [Analysis.iterPartial_const_mul]
  have hb : ∀ (k j : Fin 2), |iteratedPartialDeriv w (pd j (fun y ↦ B.U t y k)) 0| ≤
      P ^ (M + 2) := by
    intro k j
    rw [iteratedPartialDeriv_pd j _ w]
    have h1 := hU t ht k (w.length + 1) (by rw [hwl]; nlinarith)
    have h2 := Analysis.abs_iteratedPartialDeriv_le_of_cnormOn (by positivity) h1
        (w ++ [j]) (by simp) 0
      (Metric.mem_ball_self (by norm_num))
    exact h2.trans (pow_le_pow_right₀ hP1 (by rw [hwl]; omega))
  calc |iteratedPartialDeriv w (pd 0 fun y ↦ B.U t y 1) 0 +
        -1 * iteratedPartialDeriv w (pd 1 fun y ↦ B.U t y 0) 0|
      ≤ |iteratedPartialDeriv w (pd 0 fun y ↦ B.U t y 1) 0| +
        |(-1 : ℝ) * iteratedPartialDeriv w (pd 1 fun y ↦ B.U t y 0) 0| :=
        abs_add_le _ _
    _ ≤ P ^ (M + 2) + P ^ (M + 2) := by
        rw [abs_mul, abs_neg, abs_one, one_mul]; exact add_le_add (hb 1 0) (hb 0 1)
    _ = 2 * P ^ (M + 2) := by ring

/-- Taylor row of the vorticity error. Above a threshold, under the envelope bounds of the first `j`
pieces, the coefficients of `FtOm_taylor`, the local velocity of piece `j` against the Taylor
gradient of the background vorticity, are at most `ν l C (log N) ^ C envScale_j N ^ (2βm) N ^ (-1)`
in `C^m`. -/
theorem cnorm_ftOm_taylor_le (Pr : Profiles) (β Cg : ℝ) :
    ∃ Nthr : ℝ, ∀ (m j : ℕ), 1 ≤ j → ∀ C₀ : ℝ, ∃ C : ℝ, ∀ (p : LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : Background} (R : RecipeKin κ p.M B) (K : S4Const) (Nprev : ℝ),
      GaugeHyp κ p B K Nprev Cg → S4Hyp R p K → AmpBound p R →
      EnvBoundUpTo Pr p R Nprev C₀ j (m + 2 * p.M + 3) →
      ∀ t ∈ Icc B.tIn B.τ, ∀ (l : ℕ) (s : Fin 2),
        Analysis.cnorm m ((Def46.FtOm_taylor R p.N (pieceFam Pr p R Nprev j) j).g l s t) ≤
          ENNReal.ofReal (B.nu κ p.N * l *
            (C * Real.log p.N ^ C * envScale p R j t * lamPow p m * p.N ^ (-(1 : ℝ)))) := by
  by_cases hβ : 0 < β
  swap
  · exact ⟨0, fun m j _ C₀ ↦ ⟨0, fun p hp ↦ absurd (hp ▸ p.β_pos) hβ⟩⟩
  set Mβ : ℕ := Nat.ceil (1 / β ^ 2) with hMβ
  clear_value Mβ
  obtain ⟨N1, hN1⟩ := phaseHyp_of_gaugeHyp β Cg
  obtain ⟨N2, hN2⟩ := envHyp_of_envBoundUpTo Pr β Cg
  obtain ⟨N3, hN3⟩ := piece_smooth_auxMain Pr β Cg
  refine ⟨max N1 (max N2 N3), fun m j hj C₀ ↦ ?_⟩
  obtain ⟨C4, hC4, e4, h4⟩ := exists_cnorm_uMpres_coef_le (m + 2 * Mβ + 3)
  set KT : ℝ := ((Mβ : ℝ) + 1) ^ 2 *
      (2 * ((Mβ : ℝ) + 1) ^ (Mβ + 2) * ((Mβ : ℝ) + 1) ^ (Mβ + 2) * 2 ^ Mβ) with hKT
  set A₀ : ℝ := 2 ^ (m + 1) * ((m : ℝ) + 1) * KT * C4 * 2 ^ e4 * |C₀| with hA₀
  set a₀ : ℝ := |C₀| + |Cg| * ((Mβ : ℝ) + e4 + 2) with ha₀
  clear_value KT A₀ a₀
  have hKT0 : 0 ≤ KT := by rw [hKT]; positivity
  refine ⟨max A₀ a₀, ?_⟩
  intro p hpβ hpN κ B R K Nprev hG hH hA hE t ht l s
  have hpN1 : N1 ≤ p.N := le_trans (le_max_left _ _) hpN
  have hpN2 : N2 ≤ p.N := le_trans ((le_max_left _ _).trans (le_max_right _ _)) hpN
  have hpN3 : N3 ≤ p.N := le_trans ((le_max_right _ _).trans (le_max_right _ _)) hpN
  have hpM : p.M = Mβ := by simp only [LayerParams.M, hpβ, hMβ]
  have hwf := hH.wf
  have hNe : Real.exp 1 ≤ p.N := hG.N_ge
  have hNpos : 0 < p.N := lt_of_lt_of_le (Real.exp_pos 1) hNe
  have hN0 : p.N ≠ 0 := hNpos.ne'
  have hN1' : 1 ≤ p.N := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hlog1 : 1 ≤ Real.log p.N := (Real.le_log_iff_exp_le hNpos).2 hNe
  have hlog0 : 0 ≤ Real.log p.N := by linarith
  have hg1 : 1 ≤ p.gauge Cg := K.P_one.trans hG.P
  have hgpow : ∀ k : ℕ, p.gauge Cg ^ k ≤ Real.log p.N ^ (|Cg| * k) := p.gauge_pow_le hlog1
  have hP : PhaseHyp (R.X t) p.M p.gammaStar K.CX (p.gammaStar * p.ell) :=
    hN1 p hpβ hpN1 R K Nprev hG hH t ht
  obtain ⟨hr, hpos, _, hFs, hFam⟩ := hN3 p hpβ hpN3 R K Nprev hG hH
  have hγ1 := hP.one_le_γ
  have hCX0 := hP.CX_pos
  have hℓ1 : p.gammaStar * p.ell ≤ 1 := hP.ℓ'_le.trans (min_le_left _ _)
  have hZj : pieceFam Pr p R Nprev j j = piece Pr p R Nprev j :=
    (pieceFam_stable Pr p R Nprev j j).1 le_rfl
  have hU0 : ∀ (i : Fin 2), (uMpres p.M R.X p.N (pieceFam Pr p R Nprev j j).om i).g 0 s t =
      fun _ ↦ 0 :=
    fun i ↦ piece_smooth_auxUM0 p.M R.X p.N _ i s t
  rcases Nat.eq_zero_or_pos l with rfl | hl1
  · have e : (Def46.FtOm_taylor R p.N (pieceFam Pr p R Nprev j) j).g 0 s t = fun _ ↦ 0 := by
      funext x
      change (if 0 ≤ (pieceFam Pr p R Nprev j j).om.L then
          (pd 0 (B.PMOm p.M t) x) * (uMpres p.M R.X p.N (pieceFam Pr p R Nprev j j).om 0).g 0
              s t x else 0) +
        (if 0 ≤ (pieceFam Pr p R Nprev j j).om.L then
          (pd 1 (B.PMOm p.M t) x) * (uMpres p.M R.X p.N (pieceFam Pr p R Nprev j j).om 1).g 0 s
              t x else 0) = 0
      rw [hU0 0, hU0 1]; simp
    rw [e]; exact cnorm_zero_fun_le m _
  by_cases hlL : l ≤ (pieceFam Pr p R Nprev j j).om.L
  swap
  · have e : (Def46.FtOm_taylor R p.N (pieceFam Pr p R Nprev j) j).g l s t = fun _ ↦ 0 := by
      funext x
      change (if l ≤ (pieceFam Pr p R Nprev j j).om.L then
          (pd 0 (B.PMOm p.M t) x) * (uMpres p.M R.X p.N (pieceFam Pr p R Nprev j j).om 0).g l
              s t x else 0) +
        (if l ≤ (pieceFam Pr p R Nprev j j).om.L then
          (pd 1 (B.PMOm p.M t) x) * (uMpres p.M R.X p.N (pieceFam Pr p R Nprev j j).om 1).g l s
              t x else 0) = 0
      rw [ite_eq_right hlL, ite_eq_right hlL, add_zero]
    rw [e]; exact cnorm_zero_fun_le m _
  set U : Fin 2 → R2 → ℝ :=
    fun i ↦ (uMpres p.M R.X p.N (pieceFam Pr p R Nprev j j).om i).g l s t with hU
  set T : Fin 2 → R2 → ℝ := fun i x ↦ pd i (B.PMOm p.M t) x with hT
  have e : (Def46.FtOm_taylor R p.N (pieceFam Pr p R Nprev j) j).g l s t = fun x ↦
      U 0 x * T 0 x + U 1 x * T 1 x := by
    funext x
    change (if l ≤ (pieceFam Pr p R Nprev j j).om.L then
        (pd 0 (B.PMOm p.M t) x) * (uMpres p.M R.X p.N (pieceFam Pr p R Nprev j j).om 0).g l
            s t x else 0) +
      (if l ≤ (pieceFam Pr p R Nprev j j).om.L then
        (pd 1 (B.PMOm p.M t) x) * (uMpres p.M R.X p.N (pieceFam Pr p R Nprev j j).om 1).g l s
            t x else 0) = _
    rw [ite_eq_left hlL, ite_eq_left hlL]
    simp only [hU, hT]
    ring
  set G0 : ℝ := max 0 (B.nu κ p.N * l * (C₀ * Real.log p.N ^ C₀ * envScale p R j t)) with hG0
  set lam : ℝ := p.N ^ (2 * p.β) with hlam
  clear_value G0 lam
  have hEnv : ∀ q : Fin 2, EnvHyp ((pieceFam Pr p R Nprev j j).om.g l q t) (p.gammaStar * p.ell)
      G0 lam (p.N * l)
      (m + 2 * Mβ + 3) := by
    intro q
    rw [hZj, ← hpM, hG0, hlam]
    exact (hN2 p hpβ hpN2 R K Nprev hG hH C₀ j (m + 2 * p.M + 3) hE j hj le_rfl t ht l hl1 q).2
  have hG00 : 0 ≤ G0 := by rw [hG0]; exact le_max_left _ _
  have hlam1 : 1 ≤ lam := (hEnv 0).one_le_lam
  have hUb : ∀ (i : Fin 2) (k : ℕ), k ≤ m →
      Analysis.cnorm k (U i) ≤ ENNReal.ofReal
        (C4 * (p.gammaStar + K.CX) ^ e4 * (G0 / (p.N * l) * lam ^ k)) :=
    fun i k hk ↦ h4 R.X t p.M p.gammaStar K.CX (p.gammaStar * p.ell) hP p.N hN1' l hl1
      _ G0 lam hEnv k
      (by rw [hpM]; omega) i s
  have hZP : (∀ (l : ℕ) (sl : Fin 2),
      ((∀ tt ∈ Icc B.tIn B.τ, ContDiff ℝ (⊤ : ℕ∞) ((((pieceFam Pr p R Nprev j j).om).g l sl) tt)) ∧
        ∀ w : List (Fin 2), ContinuousOn (fun qz : ℝ × R2 ↦
          iteratedPartialDeriv w ((((pieceFam Pr p R Nprev j j).om).g l sl) qz.1) qz.2)
        (Icc B.tIn B.τ ×ˢ univ))) := fun l' sl ↦ (hFam j j l' sl).2
  have hUs : ∀ i, ContDiff ℝ ∞ (U i) := fun i ↦
    ((piece_smooth_auxUMp R p.N hN0 hr hpos p.M hZP (hFs j j).2 i) l s).1 t ht
  have hKc : IsClosed (seedSupp Pr p R t) := by
    change IsClosed ((fun x ↦ R.backLabel t B.tIn x) ⁻¹' tsupport (fun y ↦ Pr.f (p.ell⁻¹ • y)))
    exact (isClosed_tsupport _).preimage (R.Phi B.tIn t).continuous
  have hVan : ∀ (l' : ℕ) (sl : Fin 2), ∀ x ∉ seedSupp Pr p R t,
      (pieceFam Pr p R Nprev j j).om.g l' sl t x = 0 := by
    intro l' sl x hx
    rw [hZj]
    exact image_eq_zero_of_notMem_tsupport fun hm ↦
        hx (((layer_tsupport_subset_seedSupp Pr p R K Nprev hH t ht).1 j hj l' sl).2.1 hm)
  have hUsupp : ∀ i, tsupport (U i) ⊆ Metric.ball (0 : R2) (p.gammaStar * p.ell) := by
    intro i
    have hv := uMpres_eq_zero_off (X := R.X) (N := p.N) hKc p.M hVan i l s
    exact (closure_minimal (fun x hx ↦ by_contra fun hx' ↦
        Function.mem_support.mp hx (hv x hx')) hKc).trans
      (layer_tsupport_subset_seedSupp Pr p R K Nprev hH t ht).2
  have hTT := fun i : Fin 2 ↦ cnorm_ftOm_taylor_le_auxOm hwf K.P_one p.M p.m0 hH.taylorU t ht i
  set Kc : ℝ := ((p.M : ℝ) + 1) ^ 2 *
      ((2 * K.P ^ (p.M + 2)) * ((p.M : ℝ) + 1) ^ (p.M + 2) * ((p.M : ℝ) + 1) ^ (p.M + 2) * 2 ^ p.M)
    with hKc'
  clear_value Kc
  have hKc0 : 0 ≤ Kc := by rw [hKc']; have := K.P_one; positivity
  set Bsum : ℝ := C4 * (p.gammaStar + K.CX) ^ e4 * (G0 / (p.N * l) * lam ^ m) with hBsum
  clear_value Bsum
  have hBsum0 : 0 ≤ Bsum := by rw [hBsum]; have := hγ1; have := hCX0; positivity
  have hprod : ∀ i, Analysis.cnorm m (fun x ↦ U i x * T i x) ≤
      ENNReal.ofReal (2 ^ m * Kc * (((m : ℝ) + 1) * Bsum)) := by
    intro i
    have h := cnorm_mul_le_of_deriv_bound m (U i) (T i) (p.gammaStar * p.ell) Kc 1
        (hUs i) (hUsupp i)
      (hTT i).1 hKc0 le_rfl (fun v _ y hy ↦ by
        rw [one_pow, mul_one]
        refine (hTT i).2 v y ?_
        rw [Metric.mem_ball, dist_zero_right] at hy; linarith)
    refine h.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (by positivity)))
    have hterm : ∀ k ∈ Finset.range (m + 1), Analysis.cn k (U i) * (1 : ℝ) ^ (m - k) ≤ Bsum := by
      intro k hk
      have hk' : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have h1 : Analysis.cn k (U i) ≤ C4 * (p.gammaStar + K.CX) ^ e4 * (G0 / (p.N * l) * lam ^ k) :=
        ENNReal.toReal_le_of_le_ofReal (by positivity) (hUb i k hk')
      rw [one_pow, mul_one]
      calc Analysis.cn k (U i) ≤ C4 * (p.gammaStar + K.CX) ^ e4 * (G0 / (p.N * l) * lam ^ k) := h1
        _ ≤ C4 * (p.gammaStar + K.CX) ^ e4 * (G0 / (p.N * l) * lam ^ m) := by
            gcongr
        _ = Bsum := by rw [hBsum]
    calc ∑ k ∈ Finset.range (m + 1), Analysis.cn k (U i) * (1 : ℝ) ^ (m - k)
        ≤ ∑ _ ∈ Finset.range (m + 1), Bsum := Finset.sum_le_sum hterm
      _ = ((m : ℝ) + 1) * Bsum := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
  rw [e]
  have hTs : ∀ i, ContDiff ℝ ∞ (T i) := fun i ↦ (hTT i).1
  refine (cnorm_add_le_ofReal ((hUs 0).mul (hTs 0)) ((hUs 1).mul (hTs 1)) (by positivity)
      (by positivity)
    (hprod 0) (hprod 1)).trans (ENNReal.ofReal_le_ofReal ?_)
  have henv0 : 0 ≤ envScale p R j t := by
    unfold envScale
    have := (hA t ht).1
    have : 0 < p.thetaSeed := by unfold LayerParams.thetaSeed; exact Real.rpow_pos_of_pos hNpos _
    positivity
  have hν0 : 0 ≤ B.nu κ p.N := by unfold Background.nu; positivity
  have hG0le : G0 / (p.N * l) ≤
      B.nu κ p.N * l * (|C₀| * Real.log p.N ^ |C₀| * envScale p R j t * p.N ^ (-(1 : ℝ))) := by
    have hC : C₀ * Real.log p.N ^ C₀ ≤ |C₀| * Real.log p.N ^ |C₀| := by
      rcases le_or_gt 0 C₀ with hc | hc
      · rw [abs_of_nonneg hc]
      · have h1 : C₀ * Real.log p.N ^ C₀ ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg hc.le (Real.rpow_nonneg hlog0 _)
        have h2 : 0 ≤ |C₀| * Real.log p.N ^ |C₀| := by positivity
        linarith
    have h1 : G0 ≤ B.nu κ p.N * l * (|C₀| * Real.log p.N ^ |C₀| * envScale p R j t) := by
      rw [hG0]
      refine max_le (by positivity) ?_
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hC henv0) (by positivity)
    have hl1' : (1 : ℝ) ≤ l := by exact_mod_cast hl1
    have hNinv : p.N ^ (-(1 : ℝ)) = p.N⁻¹ := Real.rpow_neg_one p.N
    calc G0 / (p.N * l) ≤ B.nu κ p.N * l *
          (|C₀| * Real.log p.N ^ |C₀| * envScale p R j t) / (p.N * l) :=
          div_le_div_of_nonneg_right h1 (by positivity)
      _ = B.nu κ p.N * 1 * (|C₀| * Real.log p.N ^ |C₀| * envScale p R j t * p.N ^ (-(1 : ℝ))) := by
          rw [hNinv]; field_simp
      _ ≤ B.nu κ p.N * l * (|C₀| * Real.log p.N ^ |C₀| * envScale p R j t * p.N ^ (-(1 : ℝ))) := by
          have : 0 ≤ |C₀| * Real.log p.N ^ |C₀| * envScale p R j t * p.N ^ (-(1 : ℝ)) := by
            positivity
          gcongr
  have hγg : p.gammaStar ≤ p.gauge Cg := hG.gammaStar
  have hCXg : K.CX ≤ p.gauge Cg := hG.CX
  have hPg : K.P ≤ p.gauge Cg := hG.P
  have hP0 : 0 ≤ K.P := le_trans zero_le_one K.P_one
  have hF2 : (p.gammaStar + K.CX) ^ e4 ≤ 2 ^ e4 * p.gauge Cg ^ e4 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) (by linarith) _
  have hF1 : Kc ≤ KT * p.gauge Cg ^ (Mβ + 2) := by
    rw [hKc', hpM]
    have h1 : K.P ^ (Mβ + 2) ≤ p.gauge Cg ^ (Mβ + 2) := pow_le_pow_left₀ hP0 hPg _
    calc ((Mβ : ℝ) + 1) ^ 2 * ((2 * K.P ^ (Mβ + 2)) * ((Mβ : ℝ) + 1) ^ (Mβ + 2) *
        ((Mβ : ℝ) + 1) ^ (Mβ + 2) * 2 ^ Mβ)
        = KT * K.P ^ (Mβ + 2) := by rw [hKT]; ring
      _ ≤ KT * p.gauge Cg ^ (Mβ + 2) := mul_le_mul_of_nonneg_left h1 hKT0
  have hlamPow : lam ^ m = lamPow p m := by
    rw [hlam, lamPow, ← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]
  have hX0 : 0 ≤ B.nu κ p.N * l * (envScale p R j t * lamPow p m * p.N ^ (-(1 : ℝ))) := by
    have : 0 ≤ lamPow p m := Real.rpow_nonneg hNpos.le _
    positivity
  have step1 : 2 ^ m * Kc * (((m : ℝ) + 1) * Bsum) + 2 ^ m * Kc * (((m : ℝ) + 1) * Bsum) ≤
      A₀ * p.gauge Cg ^ (Mβ + e4 + 2) * Real.log p.N ^ |C₀| *
        (B.nu κ p.N * l * (envScale p R j t * lamPow p m * p.N ^ (-(1 : ℝ)))) := by
    have eq : 2 ^ m * Kc * (((m : ℝ) + 1) * Bsum) + 2 ^ m * Kc * (((m : ℝ) + 1) * Bsum) =
        (2 ^ (m + 1) * ((m : ℝ) + 1) * C4) * Kc * (p.gammaStar + K.CX) ^ e4 *
          (G0 / (p.N * l)) * lam ^ m := by
      rw [hBsum]
      generalize (p.gammaStar + K.CX) ^ e4 = ge
      generalize G0 / (p.N * l) = gl
      ring
    rw [eq, hlamPow]
    have ha0 : 0 ≤ 2 ^ (m + 1) * ((m : ℝ) + 1) * C4 := by positivity
    have hlp : 0 ≤ lamPow p m := Real.rpow_nonneg hNpos.le _
    calc (2 ^ (m + 1) * ((m : ℝ) + 1) * C4) * Kc * (p.gammaStar + K.CX) ^ e4 *
          (G0 / (p.N * l)) * lamPow p m
        ≤ (2 ^ (m + 1) * ((m : ℝ) + 1) * C4) * (KT * p.gauge Cg ^ (Mβ + 2)) *
            (2 ^ e4 * p.gauge Cg ^ e4) *
            (B.nu κ p.N * l * (|C₀| * Real.log p.N ^ |C₀| * envScale p R j t * p.N ^ (-(1 : ℝ)))) *
              lamPow p m := by
          apply mul_le_mul_of_nonneg_right _ hlp
          apply mul_le_mul _ hG0le (by positivity) (by positivity)
          apply mul_le_mul _ hF2 (by positivity) (by positivity)
          exact mul_le_mul_of_nonneg_left hF1 ha0
      _ = A₀ * p.gauge Cg ^ (Mβ + e4 + 2) * Real.log p.N ^ |C₀| *
            (B.nu κ p.N * l * (envScale p R j t * lamPow p m * p.N ^ (-(1 : ℝ)))) := by
          rw [hA₀]
          generalize p.gauge Cg = g
          generalize Real.log p.N ^ |C₀| = LC
          generalize p.N ^ (-(1 : ℝ)) = N4
          generalize envScale p R j t = ev
          generalize lamPow p m = lp
          generalize B.nu κ p.N = nu
          ring
  refine step1.trans ?_
  have hgp := hgpow (Mβ + e4 + 2)
  have hLa : p.gauge Cg ^ (Mβ + e4 + 2) * Real.log p.N ^ |C₀| ≤ Real.log p.N ^ a₀ := by
    calc p.gauge Cg ^ (Mβ + e4 + 2) * Real.log p.N ^ |C₀| ≤
          Real.log p.N ^ (|Cg| * ((Mβ + e4 + 2 : ℕ) : ℝ)) * Real.log p.N ^ |C₀| :=
          mul_le_mul_of_nonneg_right hgp (Real.rpow_nonneg hlog0 _)
      _ = Real.log p.N ^ a₀ := by
          rw [← Real.rpow_add (by linarith), ha₀]; congr 1; push_cast; ring
  have hA0C : A₀ ≤ max A₀ a₀ := le_max_left _ _
  have haC : Real.log p.N ^ a₀ ≤ Real.log p.N ^ (max A₀ a₀) :=
    Real.rpow_le_rpow_of_exponent_le hlog1 (le_max_right _ _)
  have hA00 : 0 ≤ A₀ := by rw [hA₀]; positivity
  calc A₀ * p.gauge Cg ^ (Mβ + e4 + 2) * Real.log p.N ^ |C₀| * (B.nu κ p.N * l *
      (envScale p R j t * lamPow p m * p.N ^ (-(1 : ℝ))))
      = A₀ * (p.gauge Cg ^ (Mβ + e4 + 2) * Real.log p.N ^ |C₀|) *
        (B.nu κ p.N * l * (envScale p R j t * lamPow p m * p.N ^ (-(1 : ℝ)))) := by
        linarith
    _ ≤ (max A₀ a₀) * Real.log p.N ^ (max A₀ a₀) *
        (B.nu κ p.N * l * (envScale p R j t * lamPow p m * p.N ^ (-(1 : ℝ)))) := by
        apply mul_le_mul_of_nonneg_right _ hX0
        exact mul_le_mul hA0C (hLa.trans haC) (by positivity) (le_trans hA00 hA0C)
    _ = _ := by ring

end Layer
end BoussinesqBlowup
