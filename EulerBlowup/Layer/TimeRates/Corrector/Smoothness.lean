/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Analysis.PresentationCalculus

public import EulerBlowup.Layer.TimeRates.BraceParts
import CAS.CEGA
import EulerBlowup.Layer.TimeRates.Fields.LayerSums
import EulerBlowup.Layer.TimeRates.Transport.Smoothness

/-!
# Smoothness of the corrector residual

The corrector residuals are smooth in time: both are jointly smooth in time and space
(`time_rates_force_corr_smooth_ring`). The proof starts from the joint smoothness of the vorticity
of the pieces and of its causal time derivative
(`time_rates_force_corr_smooth_ring_s_asm_2_aux_causalDeriv`).
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff ENNReal NNReal
open BoussinesqBlowup.Layer (seedMode)

namespace EulerBlowup
open BoussinesqBlowup
namespace Ring
namespace Layer

variable {g : RingGeom}

/-- The vorticity of the pieces is jointly smooth and supported in the closed ball of radius `γ* ℓ`,
the correction coefficient is smooth on the stage, and its derivative within `[tIn, s]` equals its
derivative within the stage. -/
theorem time_rates_force_corr_smooth_ring_s_asm_2_aux_causalDeriv (Pr : Layer.Profiles)
    (p : Layer.LayerParams) {κ : ℝ} {g : RingGeom}
    {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev Cg : ℝ)
    (hH : RecipeHyp p R K Nprev Cg) :
    ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ omegaPiecesR Pr p R Nprev z.1 z.2) (Icc B.tIn B.τ ×ˢ univ) ∧
    (∀ s ∈ Icc B.tIn B.τ, tsupport (omegaPiecesR Pr p R Nprev s) ⊆
      Metric.closedBall (0 : R2) (p.gammaStar * p.ell)) ∧
    ContDiffOn ℝ ∞ (corrCoeffN Pr p R Nprev) (Icc B.tIn B.τ) ∧
    ∀ s ∈ Icc B.tIn B.τ, derivWithin (corrCoeffN Pr p R Nprev) (Icc B.tIn s) s =
      derivWithin (corrCoeffN Pr p R Nprev) (Icc B.tIn B.τ) s := by
  classical
  have hwf := hH.wf
  have hab : B.tIn < B.τ := hwf.tIn_lt
  have htIn : B.tIn ∈ Icc B.tIn B.τ := left_mem_Icc.2 hab.le
  have hUq : UniqueDiffOn ℝ (Icc B.tIn B.τ) := uniqueDiffOn_Icc hab
  have hM1 : 1 ≤ p.M := by
    unfold Layer.LayerParams.M; exact Nat.one_le_ceil_iff.2 (by have := p.β_pos; positivity)
  have hmu := pjw_s_pot_6_aux2_mu B hwf
  set Kp : Set R2 := Metric.closedBall (0 : R2) (p.gammaStar * p.ell)
  have hKpcl : IsClosed Kp := Metric.isClosed_closedBall
  have toTs : ∀ {f : R2 → ℝ} {A : Set R2}, IsClosed A → (∀ x ∉ A, f x = 0) → tsupport f ⊆ A :=
    fun hA hf ↦ closure_minimal (fun x hx ↦ by by_contra h; exact hx (hf x h)) hA
  obtain ⟨hΦ, hRh⟩ := pjw_s_pot_6_auxdProps R hwf hH.coefSmooth.1 hH.coefSmooth.2.1 hmu
  have hsupp := pjw_s_pot_6_auxdSupp Pr p R K Nprev Cg hH
  obtain ⟨_, hFt⟩ := pjw_s_pot_6_auxdFam Pr p R Nprev hwf hΦ hRh _ hsupp
    (pjw_s_pot_6_aux2_Ft_of_supp B p R K Nprev Cg hH)
  have hPv : ∀ j, ∀ s ∈ Icc B.tIn B.τ,
      (∀ x ∉ Kp, Layer.Pres2.realTh R.X p.N (piece Pr p R Nprev j) s x = 0) ∧
      (∀ x ∉ Kp, Layer.Pres2.realOm R.X p.N (piece Pr p R Nprev j) s x = 0) := fun j s hs ↦
    Layer.Fgood_jointSmooth_auxRealSupp R.X p.N (t := s)
      ⟨fun l sl x hx ↦ (hsupp j j s hs l sl x hx).1, fun l sl x hx ↦ (hsupp j j s hs l sl x hx).2⟩
  have hompz : ∀ s ∈ Icc B.tIn B.τ, ∀ x ∉ Kp, omegaPiecesR Pr p R Nprev s x = 0 := by
    intro s hs x hx
    unfold omegaPiecesR omUpTo
    exact Finset.sum_eq_zero fun j _ ↦ (hPv (j + 1) s hs).2 x hx
  have homp : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ omegaPiecesR Pr p R Nprev z.1 z.2)
      (Icc B.tIn B.τ ×ˢ univ) := by
    have h : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ ∑ j ∈ Finset.range p.M,
        Layer.Pres2.realOm R.X p.N (piece Pr p R Nprev (j + 1)) z.1 z.2) (Icc B.tIn B.τ ×ˢ univ) :=
      ContDiffOn.sum fun j _ ↦ (pjw_s_pot_6_aux2_real B R hwf p.N (P := piece Pr p R Nprev (j + 1))
        (fun l sl ↦ (hFt (j + 1) (by omega) l sl).1) (fun l sl ↦
          (hFt (j + 1) (by omega) l sl).2.1)).2
    exact h.congr fun z _ ↦ rfl
  have hramp0 : ramp Pr B Nprev B.tIn = 0 := by
    change BoussinesqBlowup.Layer.ramp Pr B.toBackground Nprev B.tIn = 0
    simp [BoussinesqBlowup.Layer.ramp, Pr.hw.zero]
  have hwb0 : deriv Pr.wb 0 = 0 := by
    have hd : HasDerivAt Pr.wb (deriv Pr.wb 0) 0 :=
      ((Pr.hw.smooth.differentiable (by simp)).differentiableAt).hasDerivAt
    have h1 : derivWithin Pr.wb (Set.Iic (0 : ℝ)) 0 = deriv Pr.wb 0 :=
      hd.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iic 0)
    have h2 : derivWithin Pr.wb (Set.Iic (0 : ℝ)) 0 =
        derivWithin (fun _ : ℝ ↦ (0 : ℝ)) (Set.Iic (0 : ℝ)) 0 :=
      derivWithin_congr (fun s hs ↦ Pr.hw.zero s hs) (Pr.hw.zero 0 le_rfl)
    rw [← h1, h2]; simp
  have hrampD0 : rampDeriv Pr B Nprev B.tIn = 0 := by
    change BoussinesqBlowup.Layer.rampDeriv Pr B.toBackground Nprev B.tIn = 0
    simp [BoussinesqBlowup.Layer.rampDeriv, hwb0]
  have hPF0 : ∀ (j i : ℕ) (l : ℕ) (sl : Fin 2) (x : R2),
      (pieceFam Pr p R Nprev j i).th.g l sl B.tIn x = 0 ∧
      (pieceFam Pr p R Nprev j i).om.g l sl B.tIn x = 0 := by
    intro j
    induction j with
    | zero => intro i l sl x; exact ⟨rfl, rfl⟩
    | succ j ih =>
      intro i l sl x
      simp only [pieceFam]
      split_ifs with h1 h2 h3
      · exact ih i l sl x
      · constructor <;>
          simp [mainPiece, Layer.Pres2.smulTime, Analysis.Pres.smulFun, hramp0]
      · constructor <;>
          simp [Def46r.nextPiece, Layer.duhamel, intervalIntegral.integral_same]
      · exact ⟨rfl, rfl⟩
  have hL43 : FirstOrderHypRing R p.N :=
    { wf := hH.wf, kappa_pos := hH.gauge.kappa.1
      Aflat_pos := lt_of_lt_of_le one_pos hH.gauge.Aflat.1
      N_pos := lt_of_lt_of_le (Real.exp_pos 1) hH.gauge.N_ge, one_le_M := hM1
      cont := ⟨hH.coefSmooth.1.continuousOn, hH.coefSmooth.2.1.continuousOn,
          hH.coefSmooth.2.2.continuousOn⟩ }
  have hJs := piece_jointSmooth_ring Pr p.β Cg p rfl R K Nprev hH
  have hLz : ∀ (l : ℕ) (q : Fin 2) (x : R2),
      LmodeOm R p.N l q (fun _ ↦ (0 : ℝ)) (fun _ ↦ (0 : ℝ)) B.tIn x = 0 := by
    intro l q x
    have hpd0 : ∀ (i : Fin 2) (y : R2), pd i (fun _ : R2 ↦ (0 : ℝ)) y = 0 := by intro i y; simp [pd]
    simp [LmodeOm, advect, hpd0]
  have hflatPiece : ∀ j, 1 ≤ j → ∀ x : R2,
      HasDerivWithinAt (fun s ↦ Layer.Pres2.realOm R.X p.N (piece Pr p R Nprev j) s x) 0
        (Icc B.tIn B.τ) B.tIn := by
    intro j hj x
    rcases eq_or_lt_of_le hj with h1 | h1
    · subst h1
      have hmain : piece Pr p R Nprev 1 = mainPiece Pr p R Nprev := by rfl
      have hm : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ ((z.1, B.tIn), z.2)) (Icc B.tIn B.τ ×ˢ univ) :=
        (contDiffOn_fst.prodMk contDiffOn_const).prodMk contDiffOn_snd
      have hmt : Set.MapsTo (fun z : ℝ × R2 ↦ ((z.1, B.tIn), z.2)) (Icc B.tIn B.τ ×ˢ univ)
          ((Icc B.tIn B.τ ×ˢ Icc B.tIn B.τ) ×ˢ univ) := fun z hz ↦
        Set.mem_prod.mpr ⟨Set.mem_prod.mpr ⟨(Set.mem_prod.mp hz).1, htIn⟩, mem_univ _⟩
      have hsol : ∀ (l : ℕ) (sl : Fin 2),
          ContDiffOn ℝ ∞ (Function.uncurry ((Layer.solOp R p.N B.tIn (seedMode Pr p)).th.g l sl))
            (Icc B.tIn B.τ ×ˢ univ) ∧
          ContDiffOn ℝ ∞ (Function.uncurry ((Layer.solOp R p.N B.tIn (seedMode Pr p)).om.g l sl))
            (Icc B.tIn B.τ ×ˢ univ) := by
        intro l sl
        obtain ⟨h1, h2⟩ := pjw_s_pot_6_auxdSol R p.N hΦ hRh (pjw_s_pot_6_auxdSeed B Pr p).1
          (pjw_s_pot_6_auxdSeed B Pr p).2 l sl
        exact ⟨(h1.comp hm hmt).congr fun z _ ↦ rfl, (h2.comp hm hmt).congr fun z _ ↦ rfl⟩
      have hRsol := pjw_s_pot_6_aux2_real B R hwf p.N (P := Layer.solOp R p.N B.tIn (seedMode Pr p))
        (fun l sl ↦ (hsol l sl).1) (fun l sl ↦ (hsol l sl).2)
      set G : ℝ → ℝ :=
        fun s ↦ Layer.Pres2.realOm R.X p.N (Layer.solOp R p.N B.tIn (seedMode Pr p)) s x
      have hGd : DifferentiableWithinAt ℝ G (Icc B.tIn B.τ) B.tIn :=
        (((Layer.timeRows_mul_fun_aux_tslice hab _ hRsol.2 x) B.tIn htIn).differentiableWithinAt
          (by simp)).mono le_rfl
      have hr := (Layer.ramp_hasDerivAt Pr B.toBackground Nprev B.tIn).2.hasDerivWithinAt
          (s := Icc B.tIn B.τ)
      have hprod := hr.mul hGd.hasDerivWithinAt
      have e : (fun s ↦ Layer.Pres2.realOm R.X p.N (piece Pr p R Nprev 1) s x) = fun s ↦
          ramp Pr B Nprev s * G s := by
        funext s
        rw [hmain]
        exact (Layer.realPres2_linear R.X p.N _ Layer.Pres2.zero (fun _ ↦ Layer.Pres2.zero) 0
            (ramp Pr B Nprev) s x).2.2.2.2.2.2.2
      rw [e]
      have hval : rampDeriv Pr B Nprev B.tIn * G B.tIn + ramp Pr B Nprev B.tIn *
          derivWithin G (Icc B.tIn B.τ) B.tIn = 0 := by
        cas
      exact hval ▸ hprod
    · obtain ⟨J, rfl⟩ : ∃ J, j = J + 1 := ⟨j - 1, by omega⟩
      have hJ : 1 ≤ J := by omega
      set H := Layer.Pres2.neg (Ftilde Pr p R Nprev J) with hHdef
      have hpiece : piece Pr p R Nprev (J + 1) = Layer.duhamel R p.N H := by
        rw [hHdef]
        change pieceFam Pr p R Nprev (J + 1) (J + 1) = _
        rw [pieceFam]
        simp only [ite_eq_right (show ¬ (J + 1 ≤ J) by omega), ite_true,
            ite_eq_right (show J ≠ 0 by omega)]
        rfl
      have hsm : ∀ l q, ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ H.th.coef l q z.1 z.2)
          (Icc B.tIn B.τ ×ˢ univ) ∧
          ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ H.om.coef l q z.1 z.2) (Icc B.tIn B.τ ×ˢ univ) := by
        intro l q
        obtain ⟨-, -, hjθ, hjω⟩ := hJs J hJ l q
        rw [hHdef]
        constructor
        · by_cases hl : l ≤ (Ftilde Pr p R Nprev J).th.L
          · have e : (fun z : ℝ × R2 ↦
                (Layer.Pres2.neg (Ftilde Pr p R Nprev J)).th.coef l q z.1 z.2) =
                fun z ↦ -((Ftilde Pr p R Nprev J).th.g l q z.1 z.2) := by
              funext z; simp [Layer.Pres2.neg, Analysis.Pres.neg, Analysis.Pres.coef, hl]
            rw [e]; exact hjθ.neg
          · have e : (fun z : ℝ × R2 ↦
                (Layer.Pres2.neg (Ftilde Pr p R Nprev J)).th.coef l q z.1 z.2) =
                fun _ ↦ 0 := by
              funext z; simp [Layer.Pres2.neg, Analysis.Pres.neg, Analysis.Pres.coef, hl]
            rw [e]; exact contDiffOn_const
        · by_cases hl : l ≤ (Ftilde Pr p R Nprev J).om.L
          · have e : (fun z : ℝ × R2 ↦
                (Layer.Pres2.neg (Ftilde Pr p R Nprev J)).om.coef l q z.1 z.2) =
                fun z ↦ -((Ftilde Pr p R Nprev J).om.g l q z.1 z.2) := by
              funext z; simp [Layer.Pres2.neg, Analysis.Pres.neg, Analysis.Pres.coef, hl]
            rw [e]; exact hjω.neg
          · have e : (fun z : ℝ × R2 ↦
                (Layer.Pres2.neg (Ftilde Pr p R Nprev J)).om.coef l q z.1 z.2) =
                fun _ ↦ 0 := by
              funext z; simp [Layer.Pres2.neg, Analysis.Pres.neg, Analysis.Pres.coef, hl]
            rw [e]; exact contDiffOn_const
      have h0 : ∀ q, ∀ s ∈ Icc B.tIn B.τ, H.th.coef 0 q s = 0 ∧ H.om.coef 0 q s = 0 := by
        intro q s _
        obtain ⟨-, -, -, -, -, -, hb1, hb2⟩ := piece_bands_ring Pr p R Nprev J hJ
        rw [hHdef]
        constructor
        · funext y
          rcases Analysis.coef_eq_g_or_eq_zero (Layer.Pres2.neg (Ftilde Pr p R Nprev J)).th 0
              q s with hc | hc
          · rw [hc]; simp [Layer.Pres2.neg, Analysis.Pres.neg, hb1 q s]
          · rw [hc]; rfl
        · funext y
          rcases Analysis.coef_eq_g_or_eq_zero (Layer.Pres2.neg (Ftilde Pr p R Nprev J)).om 0
              q s with hc | hc
          · rw [hc]; simp [Layer.Pres2.neg, Analysis.Pres.neg, hb2 q s]
          · rw [hc]; rfl
      have hD := (duhamel_hasDerivWithinAt R p.N hL43 H hsm h0 B.tIn htIn x).2
      rw [hpiece]
      have hFt0 := Ft_eq_zero_off_ring R p.N (t := B.tIn) isClosed_empty
        (Z := pieceFam Pr p R Nprev J)
        (fun i ↦ ⟨fun l sl y _ ↦ (hPF0 J i l sl y).1, fun l sl y _ ↦ (hPF0 J i l sl y).2⟩) J
      have hH0 : Layer.Pres2.realOm R.X p.N H B.tIn x = 0 := by
        rw [hHdef, (Layer.realPres2_linear R.X p.N (Ftilde Pr p R Nprev J) Layer.Pres2.zero
            (fun _ ↦ Layer.Pres2.zero) 0
          (fun _ ↦ 0) B.tIn x).2.2.2.1]
        have := (Layer.Fgood_jointSmooth_auxRealSupp R.X p.N (t := B.tIn) hFt0).2 x
            (Set.notMem_empty x)
        change -Layer.Pres2.realOm R.X p.N (Ftilde Pr p R Nprev J) B.tIn x = 0
        rw [show Ftilde Pr p R Nprev J =
            Def46r.Ft B R p.N (pieceFam Pr p R Nprev J) J from rfl, this, neg_zero]
      have hduh0 : ∀ (l : ℕ) (q : Fin 2), (Layer.duhamel R p.N H).th.g l q B.tIn = (fun _ ↦ 0) ∧
          (Layer.duhamel R p.N H).om.g l q B.tIn = (fun _ ↦ 0) := by
        intro l q; constructor <;> funext y <;> simp [Layer.duhamel, intervalIntegral.integral_same]
      have hsum0 : ∑ l ∈ Finset.range (max H.th.L H.om.L + 1), ∑ q : Fin 2,
          LmodeOm R p.N l q ((Layer.duhamel R p.N H).th.g l q B.tIn)
            ((Layer.duhamel R p.N H).om.g l q B.tIn) B.tIn x = 0 :=
        Finset.sum_eq_zero fun l _ ↦ Finset.sum_eq_zero fun q _ ↦ by
          rw [(hduh0 l q).1, (hduh0 l q).2]; exact hLz l q x
      have hval : Layer.Pres2.realOm R.X p.N H B.tIn x + ∑ l ∈ Finset.range (max H.th.L H.om.L + 1),
          ∑ q : Fin 2,
          LmodeOm R p.N l q ((Layer.duhamel R p.N H).th.g l q B.tIn)
            ((Layer.duhamel R p.N H).om.g l q B.tIn) B.tIn x = 0 := by
        linarith
      exact hval ▸ hD
  have hflatPieces : ∀ x : R2, derivWithin (fun s ↦ omegaPiecesR Pr p R Nprev s x) (Icc B.tIn B.τ)
      B.tIn = 0 := by
    intro x
    have h : HasDerivWithinAt (fun s ↦ omegaPiecesR Pr p R Nprev s x)
        (∑ _ ∈ Finset.range p.M, (0 : ℝ)) (Icc B.tIn B.τ) B.tIn := by
      have e : (fun s ↦ omegaPiecesR Pr p R Nprev s x) =
          fun s ↦ ∑ j ∈ Finset.range p.M,
            Layer.Pres2.realOm R.X p.N (piece Pr p R Nprev (j + 1)) s x := by
        rfl
      rw [e]
      have hs := HasDerivWithinAt.sum (u := Finset.range p.M) fun j _ ↦
          hflatPiece (j + 1) (by omega) x
      simpa only [Finset.sum_fn] using hs
    rw [h.derivWithin (hUq B.tIn htIn)]
    simp
  have hompF : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ omegaPiecesR Pr p R Nprev z.1 z.2)
      (Icc B.tIn B.τ ×ˢ univ) := homp
  have hompS : ∀ t ∈ Icc B.tIn B.τ, tsupport (omegaPiecesR Pr p R Nprev t) ⊆
      Metric.ball (0 : R2) (p.gammaStar * p.ell + 1) :=
    fun t ht ↦ (toTs hKpcl (hompz t ht)).trans (Metric.closedBall_subset_ball (by linarith))
  have hcF := corrCoeffR_timeRows_ring hab (p.gammaStar * p.ell + 1)
      (omegaPiecesR Pr p R Nprev) hompF hompS
  have hc1 : derivWithin (corrCoeffN Pr p R Nprev) (Icc B.tIn B.τ) B.tIn = 0 := by
    have h1 := hcF.2.1 1 B.tIn htIn
    rw [iteratedDerivWithin_one] at h1
    have e : corrCoeffN Pr p R Nprev = corrCoeffR (omegaPiecesR Pr p R Nprev) := by funext t; rfl
    rw [e, h1]
    have e2 :
        (fun x ↦ iteratedDerivWithin 1 (fun s ↦ omegaPiecesR Pr p R Nprev s x)
          (Icc B.tIn B.τ) B.tIn) = fun _ ↦ 0 := by
      cas
    rw [e2]; simp
  have hd_eq : ∀ s ∈ Icc B.tIn B.τ, derivWithin (corrCoeffN Pr p R Nprev) (Icc B.tIn s) s =
      derivWithin (corrCoeffN Pr p R Nprev) (Icc B.tIn B.τ) s := by
    intro s hs
    rcases eq_or_lt_of_le hs.1 with h | h
    · rw [← h, hc1]
      apply derivWithin_zero_of_not_accPt
      rw [Set.Icc_self, accPt_principal_iff_nhdsWithin]
      simp
    · exact derivWithin_subset (Set.Icc_subset_Icc le_rfl hs.2)
          ((uniqueDiffOn_Icc h) s ⟨h.le, le_rfl⟩)
        ((hcF.1.differentiableOn (by simp)) s hs)
  exact ⟨homp, fun s hs ↦ toTs hKpcl (hompz s hs), hcF.1, hd_eq⟩

/-- The corrector residuals are smooth in time: both are jointly smooth on the stage and the
vorticity residual is supported in the disc of radius `2 R₀`. -/
theorem time_rates_force_corr_smooth_ring (g : RingGeom) (Kop : (R2 → ℝ) → R2 → R2)
    (hK : Ring3D.KaxiFacts g.r₀ Kop)
    (Pr : Layer.Profiles) (β Cg : ℝ) (χ₀ : R2 → ℝ) (hχ : IsCorrectorBumpN g χ₀) :
    ∃ Nthr : ℝ, ∀ (p : Layer.LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K Nprev Cg → S4GlobalHypRing B p K → AmpBound p R →
      (∀ t ∈ Icc B.tIn B.τ, t ≤ B.tIn + Nprev⁻¹ → ‖R.Rtil t B.tIn‖ ≤ Real.exp 3) →
      Nprev⁻¹ ≤ 2 / B.sigma κ →
      Layer.EnvSmooth (Icc B.tIn B.τ) (corrResGam Kop Pr p R Nprev χ₀) ∧
      (Layer.EnvSmooth (Icc B.tIn B.τ) (corrResOm Kop Pr p R Nprev χ₀) ∧
        ∀ s ∈ Icc B.tIn B.τ, tsupport (corrResOm Kop Pr p R Nprev χ₀ s) ⊆
          Metric.closedBall (0 : R2) (2 * g.R₀)) := by
  classical
  obtain ⟨NL, hL⟩ := layer_jointSmooth_ring g Kop hK Pr β Cg χ₀ hχ
  refine ⟨NL, ?_⟩
  intro p hpβ hpN κ B R K Nprev hH hGl hA _ _
  have hwf := hH.wf
  have hab : B.tIn < B.τ := hwf.tIn_lt
  have hUq : UniqueDiffOn ℝ (Icc B.tIn B.τ) := uniqueDiffOn_Icc hab
  have hR0 := g.R₀_pos; have hr0 := g.r₀_pos; have hRle := g.R₀_le
  obtain ⟨hgam, homL, hvL, hc⟩ := hL p hpβ hpN R K Nprev hH hA
  obtain ⟨_, hr, hrR, _, _, _, _, _⟩ := pjw_s_pot_6_aux2_discharge B p R K Nprev Cg hH
  obtain ⟨hTh, hU, hOm, -, -, -, -, -, -⟩ := pjw_s_pot_6_aux2_bg B hwf
  obtain ⟨-, hrc, hradeq, hradj, hrc78, hhalf⟩ := pjw_s_pot_6_aux2_rad B hwf
  have hmu := pjw_s_pot_6_aux2_mu B hwf
  set Kp : Set R2 := Metric.closedBall (0 : R2) (p.gammaStar * p.ell)
  set K2 : Set R2 := Metric.closedBall (0 : R2) (2 * g.R₀) with hK2
  set U₃ : Set R2 := Ring3D.halfPlane (3 * g.r₀ / 4)
  have hK2cl : IsClosed K2 := Metric.isClosed_closedBall
  have hKp2 : Kp ⊆ K2 := Metric.closedBall_subset_closedBall (by linarith)
  have hU3open : IsOpen U₃ := by
    have : U₃ = (fun x : R2 ↦ x 1) ⁻¹' Set.Ioi (-(3 * g.r₀ / 4)) := by rfl
    rw [this]
    exact isOpen_Ioi.preimage (by fun_prop)
  have hK2U : K2 ⊆ U₃ := by
    intro x hx
    have h1 : |x 1| ≤ ‖x‖ := by have := PiLp.norm_apply_le x 1; rwa [Real.norm_eq_abs] at this
    have h2 : ‖x‖ ≤ 2 * g.R₀ := by simpa [hK2, Metric.mem_closedBall, dist_zero_right] using hx
    change -(3 * g.r₀ / 4) < x 1
    have := (abs_le.mp h1).1
    linarith
  have hU3D : Icc B.tIn B.τ ×ˢ U₃ ⊆
      {z : ℝ × R2 | z.1 ∈ Icc B.tIn B.τ ∧ z.2 ∈ halfPlaneN g (B.xc z.1)} := by
    intro z hz
    obtain ⟨hs, hx⟩ := Set.mem_prod.mp hz
    refine ⟨hs, (hhalf z.1 z.2).mpr ?_⟩
    rw [hradeq]
    have hx' : -(3 * g.r₀ / 4) < z.2 1 := hx
    have := hrc78 z.1 hs
    linarith
  have hU3sub : Icc B.tIn B.τ ×ˢ U₃ ⊆ Icc B.tIn B.τ ×ˢ (univ : Set R2) :=
    Set.prod_mono le_rfl (Set.subset_univ _)
  have hDsub : {z : ℝ × R2 | z.1 ∈ Icc B.tIn B.τ ∧ z.2 ∈ halfPlaneN g (B.xc z.1)} ⊆
      Icc B.tIn B.τ ×ˢ (univ : Set R2) :=
    fun z hz ↦ Set.mem_prod.mpr ⟨hz.1, mem_univ _⟩
  have toU : ∀ {f : ℝ → R2 → ℝ}, ContDiffOn ℝ ∞ (Function.uncurry f) (Icc B.tIn B.τ ×ˢ univ) →
      ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ f z.1 z.2) (Icc B.tIn B.τ ×ˢ U₃) := fun hf ↦ hf.mono hU3sub
  have hradne : ∀ z ∈ Icc B.tIn B.τ ×ˢ U₃, B.rad z.1 z.2 ≠ 0 := fun z hz ↦
    ne_of_gt ((hhalf z.1 z.2).mp (hU3D hz).2)
  have toTs : ∀ {f : R2 → ℝ} {A : Set R2}, IsClosed A → (∀ x ∉ A, f x = 0) → tsupport f ⊆ A :=
    fun hA hf ↦ closure_minimal (fun x hx ↦ by by_contra h; exact hx (hf x h)) hA
  have glue2 : ∀ {F : ℝ → R2 → ℝ},
      ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ F z.1 z.2) (Icc B.tIn B.τ ×ˢ U₃) →
      (∀ s ∈ Icc B.tIn B.τ, ∀ x ∉ K2, F s x = 0) →
      Layer.EnvSmooth (Icc B.tIn B.τ) F ∧ ∀ s ∈ Icc B.tIn B.τ, tsupport (F s) ⊆ K2 := by
    intro F hF hz
    refine ⟨?_, fun s hs ↦ toTs hK2cl (hz s hs)⟩
    intro z hzS
    have hs : z.1 ∈ Icc B.tIn B.τ := (Set.mem_prod.mp hzS).1
    by_cases hx : z.2 ∈ K2
    · have hmem : Icc B.tIn B.τ ×ˢ U₃ ∈ 𝓝[Icc B.tIn B.τ ×ˢ univ] z := by
        have h2 : {w : ℝ × R2 | w.2 ∈ U₃} ∈ 𝓝 z :=
          continuous_snd.continuousAt.preimage_mem_nhds (hU3open.mem_nhds (hK2U hx))
        filter_upwards [mem_nhdsWithin_of_mem_nhds h2, self_mem_nhdsWithin] with w hw hwS
        exact Set.mem_prod.mpr ⟨(Set.mem_prod.mp hwS).1, hw⟩
      exact (hF z (Set.mem_prod.mpr ⟨hs, hK2U hx⟩)).mono_of_mem_nhdsWithin hmem
    · have hUc : K2ᶜ ∈ 𝓝 z.2 := hK2cl.isOpen_compl.mem_nhds hx
      have h2 : {w : ℝ × R2 | w.2 ∈ K2ᶜ} ∈ 𝓝 z := continuous_snd.continuousAt.preimage_mem_nhds hUc
      have hev : (fun w : ℝ × R2 ↦ F w.1 w.2) =ᶠ[𝓝[Icc B.tIn B.τ ×ˢ univ] z] fun _ ↦ 0 := by
        filter_upwards [mem_nhdsWithin_of_mem_nhds h2, self_mem_nhdsWithin] with w hw hwS
        exact hz w.1 (Set.mem_prod.mp hwS).1 w.2 hw
      exact contDiffWithinAt_const.congr_of_eventuallyEq hev (hz z.1 hs z.2 hx)
  have hχs : ContDiff ℝ ∞ χ₀ := hχ.smooth
  have hχK : tsupport χ₀ ⊆ K2 := hχ.supp.trans ((Metric.ball_subset_closedBall).trans
    (Metric.closedBall_subset_closedBall (by linarith)))
  have hχz : ∀ x ∉ K2, χ₀ x = 0 := fun x hx ↦ image_eq_zero_of_notMem_tsupport fun h ↦ hx (hχK h)
  have hχj : ContDiffOn ℝ ∞ (Function.uncurry (fun (_ : ℝ) (x : R2) ↦ χ₀ x))
      (Icc B.tIn B.τ ×ˢ univ) :=
    (hχs.comp contDiff_snd).contDiffOn
  have hKχD := pjw_s_pot_6_auxv_KN hwf Kop hK (fun _ ↦ χ₀) (hχs.comp contDiff_snd).contDiffOn
    (ρ := g.R₀ / 2) le_rfl (fun t _ ↦ hχ.supp.trans Metric.ball_subset_closedBall)
  have hKχ : ∀ i : Fin 2, ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ corrVelR Kop B χ₀ z.1 z.2 i)
      (Icc B.tIn B.τ ×ˢ U₃) :=
    fun i ↦ (contDiffOn_euclidean.1 hKχD i).mono hU3D
  obtain ⟨hΦ, hRh⟩ := pjw_s_pot_6_auxdProps R hwf hH.coefSmooth.1 hH.coefSmooth.2.1 hmu
  have hsupp := pjw_s_pot_6_auxdSupp Pr p R K Nprev Cg hH
  obtain ⟨_, _⟩ := pjw_s_pot_6_auxdFam Pr p R Nprev hwf hΦ hRh _ hsupp
    (pjw_s_pot_6_aux2_Ft_of_supp B p R K Nprev Cg hH)
  have hPv : ∀ j, ∀ s ∈ Icc B.tIn B.τ,
      (∀ x ∉ Kp, Layer.Pres2.realTh R.X p.N (piece Pr p R Nprev j) s x = 0) ∧
      (∀ x ∉ Kp, Layer.Pres2.realOm R.X p.N (piece Pr p R Nprev j) s x = 0) := fun j s hs ↦
    Layer.Fgood_jointSmooth_auxRealSupp R.X p.N (t := s)
      ⟨fun l sl x hx ↦ (hsupp j j s hs l sl x hx).1, fun l sl x hx ↦ (hsupp j j s hs l sl x hx).2⟩
  have hgamz : ∀ s ∈ Icc B.tIn B.τ, ∀ x ∉ K2, gamLayer Pr p R Nprev s x = 0 := by
    intro s hs x hx
    unfold gamLayer gamUpTo
    exact Finset.sum_eq_zero fun j _ ↦ (hPv (j + 1) s hs).1 x fun h ↦ hx (hKp2 h)
  have hompz : ∀ s ∈ Icc B.tIn B.τ, ∀ x ∉ K2, omegaPiecesR Pr p R Nprev s x = 0 := by
    intro s hs x hx
    unfold omegaPiecesR omUpTo
    exact Finset.sum_eq_zero fun j _ ↦ (hPv (j + 1) s hs).2 x fun h ↦ hx (hKp2 h)
  have hOmz : ∀ s ∈ Icc B.tIn B.τ, ∀ x ∉ K2, B.Om s x = 0 := fun s hs x hx ↦
    image_eq_zero_of_notMem_tsupport fun h ↦ hx (hGl.omSupp s hs h)
  have hThz : ∀ s ∈ Icc B.tIn B.τ, ∀ x ∉ K2, B.Th s x = 0 := fun s hs x hx ↦
    image_eq_zero_of_notMem_tsupport fun h ↦ hx (hGl.thSupp s hs h)
  have hcj : ContDiffOn ℝ ∞ (Function.uncurry (fun (t : ℝ) (_ : R2) ↦ corrCoeffN Pr p R Nprev t))
      (Icc B.tIn B.τ ×ˢ univ) :=
    Layer.piece_jointSmooth_auxJ_const hc
  have homp : ContDiffOn ℝ ∞ (Function.uncurry (omegaPiecesR Pr p R Nprev))
      (Icc B.tIn B.τ ×ˢ univ) := by
    have h := homL.sub (hcj.mul hχj)
    refine h.congr fun z _ ↦ ?_
    simp only [Function.uncurry, omegaLayerR, omegaCorrected, corrCoeffN]
    ring
  have hgam' : ContDiffOn ℝ ∞ (Function.uncurry (gamLayer Pr p R Nprev))
      (Icc B.tIn B.τ ×ˢ univ) := hgam
  have hpdΓ := fun i ↦ pjw_s_pot_6_aux10_pdD B hwf (f := fun t x ↦
      B.Th t x + gamLayer Pr p R Nprev t x)
    ((hTh.add (hgam'.mono hDsub)).congr fun z _ ↦ rfl) i
  have hpdΩ := fun i ↦ pjw_s_pot_6_aux10_pdD B hwf (f := fun t x ↦
      B.Om t x + omegaPiecesR Pr p R Nprev t x)
    ((hOm.add (homp.mono hDsub)).congr fun z _ ↦ rfl) i
  have hpdχ := fun i ↦ Layer.piece_jointSmooth_auxJ_pderiv hUq i
      (Layer.piece_jointSmooth_auxJ_mul hcj hχj)
  have hG1 : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ corrResGam Kop Pr p R Nprev χ₀ z.1 z.2)
      (Icc B.tIn B.τ ×ˢ U₃) := by
    have h :=
      (toU hcj).mul (((hKχ 0).mul ((hpdΓ 0).mono hU3D)).add ((hKχ 1).mul ((hpdΓ 1).mono hU3D)))
    exact h.congr fun z _ ↦ by simp only [corrResGam, advect, Function.uncurry]
  have zG1 : ∀ s ∈ Icc B.tIn B.τ, ∀ x ∉ K2, corrResGam Kop Pr p R Nprev χ₀ s x = 0 := by
    intro s hs x hx
    have hz : ∀ y ∉ K2, (fun y ↦ B.Th s y + gamLayer Pr p R Nprev s y) y = 0 := fun y hy ↦ by
      simp only; rw [hThz s hs y hy, hgamz s hs y hy, add_zero]
    unfold corrResGam
    rw [time_rates_force_good_smooth_ring_s_asm_2_aux_advect_zero hK2cl _ hz x hx, mul_zero]
  obtain ⟨-, -, -, hd_eq⟩ :=
    time_rates_force_corr_smooth_ring_s_asm_2_aux_causalDeriv Pr p R K Nprev Cg hH
  have hc₁ : ContDiffOn ℝ ∞ (derivWithin (corrCoeffN Pr p R Nprev) (Icc B.tIn B.τ))
      (Icc B.tIn B.τ) :=
    hc.derivWithin hUq (by simp)
  have oS1 : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦
      derivWithin (corrCoeffN Pr p R Nprev) (Icc B.tIn z.1) z.1 *
        χ₀ z.2) (Icc B.tIn B.τ ×ˢ U₃) := by
    have h : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦
        derivWithin (corrCoeffN Pr p R Nprev) (Icc B.tIn B.τ) z.1 * χ₀ z.2)
        (Icc B.tIn B.τ ×ˢ U₃) :=
      (hc₁.comp contDiffOn_fst (fun z hz ↦ (Set.mem_prod.mp hz).1)).mul
        ((hχs.comp contDiff_snd).contDiffOn)
    exact h.congr fun z hz ↦ by rw [hd_eq z.1 (Set.mem_prod.mp hz).1]
  have oS2 : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦
      advect (fun y ↦ B.U z.1 y + vLayer Kop Pr p R Nprev χ₀ z.1 y) (fun y ↦
        corrCoeffN Pr p R Nprev z.1 * χ₀ y) z.2)
      (Icc B.tIn B.τ ×ˢ U₃) := by
    have h := ((((hU 0).mono hU3D).add (hvL 0)).mul (toU (hpdχ 0))).add
        ((((hU 1).mono hU3D).add (hvL 1)).mul (toU (hpdχ 1)))
    exact h.congr fun z _ ↦ by simp only [advect, PiLp.add_apply, Function.uncurry]; rfl
  have oS3 : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ corrCoeffN Pr p R Nprev z.1 *
      advect (corrVelR Kop B χ₀ z.1) (fun y ↦ B.Om z.1 y + omegaPiecesR Pr p R Nprev z.1 y) z.2)
        (Icc B.tIn B.τ ×ˢ U₃) :=
    ((toU hcj).mul (((hKχ 0).mul ((hpdΩ 0).mono hU3D)).add
      ((hKχ 1).mul ((hpdΩ 1).mono hU3D)))).congr fun z _ ↦ by
      rfl
  have hxdot : ∀ s ∈ Icc B.tIn B.τ, (nodeVel B.xc s) 1 = B.mu s * B.rc s := by
    intro s hs
    have h78 := hrc78 s hs
    have hne : g.rc B.xc s ≠ 0 := by
      have : B.rc s = g.rc B.xc s := rfl
      rw [← this]; exact ne_of_gt (by linarith)
    change (nodeVel B.xc s) 1 = (nodeVel B.xc s) 1 / g.rc B.xc s * g.rc B.xc s
    field_simp
  have oS4 : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦
      stretchFrame g B (fun y ↦ B.U z.1 y + vLayer Kop Pr p R Nprev χ₀ z.1 y) z.1 z.2 *
        (corrCoeffN Pr p R Nprev z.1 * χ₀ z.2)) (Icc B.tIn B.τ ×ˢ U₃) := by
    have hnum : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦
        (B.U z.1 z.2 1 + vLayer Kop Pr p R Nprev χ₀ z.1 z.2 1) +
          B.mu z.1 * B.rc z.1) (Icc B.tIn B.τ ×ˢ U₃) :=
      (((hU 1).mono hU3D).add (hvL 1)).add ((hmu.mul hrc).comp contDiffOn_fst (fun z hz ↦
        (Set.mem_prod.mp hz).1))
    have hfr : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦
        ((B.U z.1 z.2 1 + vLayer Kop Pr p R Nprev χ₀ z.1 z.2 1) + B.mu z.1 * B.rc z.1) /
          B.rad z.1 z.2 *
          (corrCoeffN Pr p R Nprev z.1 * χ₀ z.2)) (Icc B.tIn B.τ ×ˢ U₃) :=
      (hnum.div (hradj.mono hU3sub) hradne).mul ((toU hcj).mul (toU hχj))
    refine hfr.congr fun z hz ↦ ?_
    have hs := (Set.mem_prod.mp hz).1
    simp only [stretchFrame, PiLp.add_apply, hxdot z.1 hs, NodeBackground.rad]
  have oS5 : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ corrCoeffN Pr p R Nprev z.1 *
      ((corrVelR Kop B χ₀ z.1 z.2) 1 / g.radN (B.xc z.1) z.2) *
        (B.Om z.1 z.2 + omegaPiecesR Pr p R Nprev z.1 z.2)) (Icc B.tIn B.τ ×ˢ U₃) :=
    (((toU hcj).mul ((hKχ 1).div (hradj.mono hU3sub) hradne)).mul
      ((hOm.mono hU3D).add (toU homp))).congr fun z _ ↦ by
      rfl
  have hO1 : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ corrResOm Kop Pr p R Nprev χ₀ z.1 z.2)
      (Icc B.tIn B.τ ×ˢ U₃) :=
    ((((oS1.add oS2).add oS3).sub oS4).sub oS5).congr fun z _ ↦ rfl
  have zO1 : ∀ s ∈ Icc B.tIn B.τ, ∀ x ∉ K2, corrResOm Kop Pr p R Nprev χ₀ s x = 0 := by
    intro s hs x hx
    have hz2 : ∀ y ∉ K2, (fun y ↦ corrCoeffN Pr p R Nprev s * χ₀ y) y = 0 := fun y hy ↦ by
      simp only; rw [hχz y hy, mul_zero]
    have hz3 : ∀ y ∉ K2, (fun y ↦ B.Om s y + omegaPiecesR Pr p R Nprev s y) y = 0 := fun y hy ↦ by
      simp only; rw [hOmz s hs y hy, hompz s hs y hy, add_zero]
    unfold corrResOm
    rw [hχz x hx, time_rates_force_good_smooth_ring_s_asm_2_aux_advect_zero hK2cl _ hz2 x hx,
        time_rates_force_good_smooth_ring_s_asm_2_aux_advect_zero hK2cl _ hz3 x hx,
      hOmz s hs x hx, hompz s hs x hx]
    ring
  exact ⟨(glue2 hG1 zG1).1, glue2 hO1 zO1⟩

end Layer
end Ring
end EulerBlowup
