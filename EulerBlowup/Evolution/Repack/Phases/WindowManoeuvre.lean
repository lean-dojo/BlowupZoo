/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Evolution.HistoryDict
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Real.Pi.Bounds

public import EulerBlowup.Evolution.Repack.Core
import CAS.CEGA

/-!
# Repacking in the window and the manoeuvre

We specialise the repacking to the steering law of the window (`local_step_repack_window`) and of
the manoeuvre before and after the crossing (`local_step_repack_man_pre`,
`local_step_repack_man_crossed`). In the window the law times `sigW` is the strain term
`⟨ξ, D̂₀ ξ^⊥⟩ / |ξ|²` when the clamps are inactive (`local_step_repack_window_aux_lawW_rel`), and
`lawU` adds the phase-control terms (`local_step_repack_window_aux_lawU_rel`).
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology Metric
open scoped ContDiff ENNReal

namespace EulerBlowup
open BoussinesqBlowup
namespace Ring
namespace Evolution

open BoussinesqBlowup.Layer BoussinesqBlowup.ReducedSystem
open BoussinesqBlowup.Evolution.Tower
    (PhaseData PhaseBox pNorm dPu dPC dHold slowOf svOf PsiProf dPsiS dPsiC)

/-- The clamp does nothing to an operator of norm at most `RJ`. -/
private theorem local_step_repack_window_aux_clampOp {RJ : ℝ} (hRJ : 0 < RJ) {A : R2 →L[ℝ] R2}
    (h : ‖A‖ ≤ RJ) :
    clampOp RJ A = A := by
  unfold clampOp; rw [max_eq_right h, div_self hRJ.ne', one_smul]

/-- `CdotAt` is affine in the rate: `Cdot0 + a Cdot1`. -/
theorem local_step_repack_window_aux_CdotAt {g : RingGeom} (F : Frame g) (ψ₀ lam : ℝ) (z : E F)
    (D : Fin (F.k + 1) → (R2 →L[ℝ] R2)) (a : ℝ) :
    CdotAt F ψ₀ lam z D a = Cdot0 F ψ₀ lam z D + a * Cdot1 F ψ₀ lam z := by
  simp only [CdotAt, Cdot0, Cdot1, CdotBG, add_apply, FunLike.coe_smul, Pi.smul_apply,
    inner_add_right, inner_add_left, real_inner_smul_right, real_inner_smul_left]
  ring

/-- `sigW > 3/4` forces a nonzero parent wave vector. -/
theorem local_step_repack_window_aux_n_ne {g : RingGeom} (F : Frame g) (z : E F)
    (h : 3 / 4 < sigW F z) : parentXi F z ≠ 0 := by
  intro h0; unfold sigW at h; rw [h0] at h; simp at h; linarith

/-- Algebra of the window law: the rate minus the law value is minus the strain. -/
theorem local_step_repack_window_aux_solve {g : RingGeom} (F : Frame g) (z : E F)
    (D : Fin (F.k + 1) → (R2 →L[ℝ] R2))
    {υ S P : ℝ} (hn : parentXi F z ≠ 0)
    (hυ : υ * sigW F z = inner ℝ (parentXi F z) (Dhat0 F D (perp (parentXi F z))) /
      ‖parentXi F z‖ ^ 2 + P)
    (hS : S = -(inner ℝ (parentXi F z) (Dhat0 F D (perp (parentXi F z))) +
        υ * (inner ℝ (parentXi F z) (steerS0 F z (perp (parentXi F z))) + ‖parentXi F z‖ ^ 2)) /
          ‖parentXi F z‖ ^ 2) :
    υ - P = -S := by
  unfold sigW at hυ
  rw [hS]
  field_simp
  field_simp at hυ
  linarith

/-- `Dhat0` of gradients below `RJ` has norm at most `RJ`. -/
private theorem local_step_repack_window_aux_Dhat0 {g : RingGeom} (F : Frame g)
    {RJ : ℝ} (hRJ : 0 < RJ)
    (D : Fin (F.k + 1) → (R2 →L[ℝ] R2)) (hD : ∀ i, ‖D i‖ < RJ) : ‖Dhat0 F D‖ ≤ RJ := by
  unfold Dhat0; split_ifs with h
  · simp only [norm_zero]; exact hRJ.le
  · exact (hD _).le

/-- The window law times `sigW` is the strain term `⟨ξ, D̂₀ ξ^⊥⟩ / |ξ|²` when the clamps are
inactive. -/
private theorem local_step_repack_window_aux_lawW_rel {g : RingGeom} (F : Frame g)
    (RJ t : ℝ) (z : E F)
    (J D : Fin (F.k + 1) → (R2 →L[ℝ] R2)) (hRJ : 0 < RJ) (hσ : 3 / 4 < sigW F z)
    (hD : ∀ i, ‖D i‖ < RJ) :
    lawW F RJ t z J D * sigW F z = inner ℝ (parentXi F z) (Dhat0 F D (perp (parentXi F z))) /
      ‖parentXi F z‖ ^ 2 + 0 := by
  have hs : sigW F z ≠ 0 := by linarith
  unfold lawW aW denClamp
  rw [local_step_repack_window_aux_clampOp hRJ (local_step_repack_window_aux_Dhat0 F hRJ D hD),
      max_eq_left (by linarith),
    add_zero, div_mul_cancel₀ _ hs]

/-- The steering law `lawU` times `sigW` is the strain term plus the phase-control terms. -/
theorem local_step_repack_window_aux_lawU_rel {g : RingGeom} (F : Frame g) (pd : PhaseData)
    (RJ t : ℝ) (z : E F)
    (J D : Fin (F.k + 1) → (R2 →L[ℝ] R2)) (hRJ : 0 < RJ) (hD : ∀ i, ‖D i‖ < RJ)
    (hden : 1 / 2 < sigW F z - dPsiC pd (slowOf pd t) (clampC F pd z) *
      Cdot1 F pd.psi0 pd.levFloor z) :
    lawU F pd RJ t z J D * sigW F z = inner ℝ (parentXi F z) (Dhat0 F D (perp (parentXi F z))) /
      ‖parentXi F z‖ ^ 2 +
      (pd.varpi * dPsiS pd (slowOf pd t) (clampC F pd z) +
        CdotAt F pd.psi0 pd.levFloor z D (lawU F pd RJ t z J D) * dPsiC pd (slowOf pd t)
          (clampC F pd z)) := by
  have hυ : lawU F pd RJ t z J D =
      (inner ℝ (parentXi F z) (Dhat0 F D (perp (parentXi F z))) / ‖parentXi F z‖ ^ 2 +
      pd.varpi * dPsiS pd (slowOf pd t) (clampC F pd z) + dPsiC pd (slowOf pd t) (clampC F pd z) *
        Cdot0 F pd.psi0 pd.levFloor z D) /
      (sigW F z - dPsiC pd (slowOf pd t) (clampC F pd z) * Cdot1 F pd.psi0 pd.levFloor z) := by
    unfold lawU aW denClamp
    rw [local_step_repack_window_aux_clampOp hRJ (local_step_repack_window_aux_Dhat0 F hRJ D hD),
      lawU_smooth_aux_clampGr_eq F hD, max_eq_left hden.le]
  set υ := lawU F pd RJ t z J D
  have hne : sigW F z - dPsiC pd (slowOf pd t) (clampC F pd z) * Cdot1 F pd.psi0 pd.levFloor z ≠
      0 := by linarith
  rw [local_step_repack_window_aux_CdotAt]
  have h2 :
      υ * (sigW F z - dPsiC pd (slowOf pd t) (clampC F pd z) * Cdot1 F pd.psi0 pd.levFloor z) =
      inner ℝ (parentXi F z) (Dhat0 F D (perp (parentXi F z))) / ‖parentXi F z‖ ^ 2 +
        pd.varpi * dPsiS pd (slowOf pd t) (clampC F pd z) + dPsiC pd (slowOf pd t) (clampC F pd z) *
          Cdot0 F pd.psi0 pd.levFloor z D := by
    grind
  linear_combination h2

set_option maxHeartbeats 800000 in
-- 274127 heartbeats: 5 `nlinarith`, 11 `linarith`, 4 `omega`; 237-line proof, 72-line statement
/-- Repacking in the window phase: a step solved with the window law extends the run with all the
partial-run clauses. -/
theorem local_step_repack_window {g : RingGeom} {κc : ℝ} {Pr : Profiles} (Cg : ℝ → ℝ)
    (Kop : (R2 → ℝ) → R2 → R2) (hK : Ring3D.KaxiFacts g.r₀ Kop) (χ₀ : R2 → ℝ)
    (hχ : Layer.IsCorrectorBumpN g χ₀) (ηc : ℝ → ℝ) (T T' : Tower.TowerData g κc Pr)
    (b : Tower.RingBaseParams g) (hηb : ∀ s : ℝ, 0 ≤ s → b.η s = ηc (s / g.R₀)) (k : ℕ)
    (pn : LayerParams) (c : Tower.ControlMember Tower.flatScheme) (Γ : StepConsts k) (t₀ η δ' : ℝ)
    (hδ : 0 < δ') (hδη : δ' ≤ η)
    (ht₀ : T.pl.t k ≤ t₀) (hroom : t₀ + η ≤ Γ.box.Tera)
    (hrun : T.IsPartialRun (Tower.PDEIface.ofPDE g κc Pr Kop hK χ₀ hχ ηc b) Kop T' k c
      pn.β pn.Λ pn.aPrev t₀) (hB' : T'.BaseOKRing Cg b)
    (hSF : StepFacts Kop χ₀ hχ T T' b k pn c t₀ Γ) (pd : PhaseData) (hpd : pd.InBox Γ.box)
    (hsv : 1 ≤ svOf pd) (hcons : PhaseConsistent T' k c t₀ η Γ.box pd)
    (f : ℝ → E (frameOf T b k pn Γ.box.Tera))
    (Lφ Mφ : ℝ)
    (hφ : LawReg (frameOf T b k pn Γ.box.Tera) (lawU (frameOf T b k pn Γ.box.Tera) pd Γ.RJ)
      Γ.box.Tera Γ.R Γ.γ Γ.c Γ.r₀ Lφ Mφ)
    (hcompat : rateHist T' t₀ =
      rateMap (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
      (lawU (frameOf T b k pn Γ.box.Tera) pd Γ.RJ)
      (historyOf T T' b k pn Γ.box.Tera) (rateHist T') t₀)
    (hadm : Kit.VolterraAdm 0 t₀ (t₀ + δ') (historyOf T T' b k pn Γ.box.Tera)
      (Region (frameOf T b k pn Γ.box.Tera) Γ.R Γ.γ Γ.c Γ.r₀) f)
    (hball : ∀ t ∈ Icc t₀ (t₀ + δ'), f t ∈ closedBall ((historyOf T T' b k pn Γ.box.Tera) t₀) Γ.r)
    (hode : ∀ t ∈ Icc t₀ (t₀ + δ'),
      HasDerivWithinAt f (G (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
        (lawU (frameOf T b k pn Γ.box.Tera) pd Γ.RJ) (Tower.TowerData.cwt T') t₀ (rateHist T') t f)
      (Icc t₀ (t₀ + δ')) t)
    (hψC : ContDiffOn ℝ ∞ (fun t ↦ (f t).1) (Icc 0 (t₀ + δ')))
    (hclamp : ClampsInactive (frameOf T b k pn Γ.box.Tera) Kop Pr κc
      (recipeOps g Pr κc χ₀ hχ) pd Γ.RJ f
      (rateOf (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
        (lawU (frameOf T b k pn Γ.box.Tera) pd Γ.RJ) t₀ (rateHist T') f) t₀ (t₀ + δ'))
    (hslice : ∀ n, n ≤ k + 1 → ∀ t ∈ Icc t₀ (t₀ + δ'), ∀ q : Fin 2,
      ContDiffOn ℝ ∞ (fun x ↦
        (bg (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ) f
          (rateOf (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
            (lawU (frameOf T b k pn Γ.box.Tera) pd Γ.RJ) t₀ (rateHist T') f) n).U t x q)
        (Metric.ball 0 (g.r₀ / 2)))
    (hfree : ∀ j, k + 2 ≤ j → ∀ t, T.pl.t k < t → t ≤ t₀ → T'.node j t = T'.xc t)
    (hχ0 : ∀ t ∈ Icc 0 (t₀ + δ'), Tower.TowerData.chiK T' k t = 0)
    (hmsle : ∀ m, 1 ≤ m → m ≤ k → T'.pl.manStart m ≤ t₀)
    (hcwOK : CentreWeightOK (Tower.TowerData.cwt T'))
    (hwin : t₀ < pd.manStart → ∀ t ∈ Ico t₀ (t₀ + δ'),
      T'.pl.psi0 (k + 1) * Cof (frameOf T b k pn Γ.box.Tera) 1 (f t) <
        Tower.TowerData.entryXOf (k + 1) * T'.pl.psi0 (k + 1))
    (hwinEnd : t₀ < pd.manStart →
      T'.pl.psi0 (k + 1) * Cof (frameOf T b k pn Γ.box.Tera) 1 (f (t₀ + δ')) ≤
        Tower.TowerData.entryXOf (k + 1) * T'.pl.psi0 (k + 1))
    (hend : δ' = η ∨
      (t₀ < pd.manStart ∧ T'.pl.psi0 (k + 1) * Cof (frameOf T b k pn Γ.box.Tera) 1 (f (t₀ + δ')) =
        Tower.TowerData.entryXOf (k + 1) * T'.pl.psi0 (k + 1)) ∨
      (pd.manStart ≤ t₀ ∧ t₀ < pd.tCross ∧
        overTilt pd.psi0 (flatControl (slowOf pd (t₀ + δ')))
          (pd.psi0 * Cof (frameOf T b k pn Γ.box.Tera) 1 (f (t₀ + δ'))) = 1) ∨
      (pd.tCross ≤ t₀ ∧ t₀ + δ' = pd.tCross + pd.D / pd.varpi))
    (hA : t₀ < T'.pl.manStart (k + 1)) :
    ∃ T'' : Tower.TowerData g κc Pr,
      T.IsPartialRun (Tower.PDEIface.ofPDE g κc Pr Kop hK χ₀ hχ ηc b) Kop
      T'' k c pn.β pn.Λ pn.aPrev (t₀ + δ') ∧ T''.BaseOKRing Cg b ∧ RunsAgreeUpTo T'' T' k t₀ ∧
      RingRepack (frameOf T b k pn Γ.box.Tera) T' T'' f
        (rateOf (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
          (lawU (frameOf T b k pn Γ.box.Tera) pd Γ.RJ) t₀ (rateHist T') f)
        t₀ (t₀ + δ') ∧
      (δ' = η ∨ SwitchAt T'' k c (t₀ + δ')) ∧
      (T'.RunRegular k t₀ → PathClass (frameOf T b k pn Γ.box.Tera) ⊤ f (t₀ + δ') →
        ContDiffOn ℝ ∞ (rateOf (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
          (lawU (frameOf T b k pn Γ.box.Tera) pd Γ.RJ) t₀ (rateHist T') f) (Icc 0 (t₀ + δ')) →
        T''.RunRegular k (t₀ + δ')) ∧
      (∀ j, k + 2 ≤ j → ∀ t, T.pl.t k < t → t ≤ t₀ + δ' → T''.node j t = T''.xc t) ∧
      (t₀ + δ' < T''.pl.manStart (k + 1) → t₀ + δ' + 1 ≤ T''.pl.manStart (k + 1)) ∧
      (∀ m, m ≤ k + 1 → ∀ t ∈ Icc 0 (t₀ + δ'), Tower.TowerData.cwt T'' m t =
        Tower.TowerData.cwt T' m t) ∧
      t₀ + δ' ≤ T''.pl.t (k + 1) ∧ T''.pl.P = T'.pl.P := by
  classical
  obtain ⟨hagr, _, hst', -, _, -, _, _, h6', h7', _, h9', -, -, -, -, -, -, -, -⟩ := id hrun
  have hk : 1 ≤ k := hSF.hk
  have hτ : t₀ < t₀ + δ' := by linarith
  have hδr : t₀ + δ' ≤ Γ.box.Tera := by linarith
  have hbox := hSF.boxOK
  have hX : Tower.TowerData.entryXOf (k + 1) = 1 := by
    unfold Tower.TowerData.entryXOf; rw [ite_eq_right (by omega)]
  have hmanF : t₀ + η ≤ pd.manStart := hcons.man_future hA
  have hpdA : t₀ < pd.manStart := by linarith
  have hϖ0 : 0 < pd.varpi := hbox.varpi.trans_le hpd.varpi.1
  have hFk : (frameOf T b k pn Γ.box.Tera).k = k := rfl
  have htk0 : 0 ≤ T.pl.t k := hSF.tk_nonneg
  have hist : ∀ s ∈ Icc 0 t₀, f s = (historyOf T T' b k pn Γ.box.Tera) s := hadm.hist
  have hballz : ∀ t ∈ Icc t₀ (t₀ + δ'), f t ∈
      closedBall ((historyOf T T' b k pn Γ.box.Tera) t₀) Γ.r := hball
  have hAgpos : ∀ z ∈ closedBall ((historyOf T T' b k pn Γ.box.Tera) t₀) Γ.r, 0 <
      κc * AgradOf (frameOf T b k pn Γ.box.Tera) z := by
    intro z hz
    have hg : 0 < growthOf (frameOf T b k pn Γ.box.Tera) z := hSF.growth t₀ ⟨ht₀, le_rfl⟩ z hz
    have hlev : 0 < level (frameOf T b k pn Γ.box.Tera) z :=
      hbox.lev.trans (hSF.level t₀ ⟨ht₀, le_rfl⟩ z hz)
    have hη : parentXi (frameOf T b k pn Γ.box.Tera) z ≠ 0 := by
      intro h0; unfold level at hlev; rw [h0, inner_zero_right] at hlev; exact lt_irrefl _ hlev
    have hN : 0 < ((frameOf T b k pn Γ.box.Tera).P (frameOf T b k pn Γ.box.Tera).k).N :=
      Real.exp_pos _
    have hseed :
        0 < ((frameOf T b k pn Γ.box.Tera).P (frameOf T b k pn Γ.box.Tera).k).thetaSeed := by
      unfold LayerParams.thetaSeed; exact Real.rpow_pos_of_pos hN _
    rw [AgradOf, ite_eq_right (show ¬ (frameOf T b k pn Γ.box.Tera).k =
        0 from by change ¬ k = 0; omega)]
    refine mul_pos hSF.frameOK.κ_pos (mul_pos (abs_pos.2 ?_) ?_)
    · exact mul_ne_zero (mul_ne_zero (by norm_num [Tower.TowerData.sgnAmp]) hseed.ne') hg.ne'
    · rw [norm_smul, Real.norm_eq_abs, abs_of_pos hN]; exact mul_pos hN (norm_pos_iff.2 hη)
  have hψbox : ∀ z ∈ closedBall ((historyOf T T' b k pn Γ.box.Tera) t₀) Γ.r,
      0 < (T'.pl.P (k + 1)).steer * (κc * AgradOf (frameOf T b k pn Γ.box.Tera) z) ^
        (-(1 / 3 : ℝ)) ∧
      (T'.pl.P (k + 1)).steer * (κc * AgradOf (frameOf T b k pn Γ.box.Tera) z) ^ (-(1 / 3 : ℝ)) ≤
        1 := fun z hz ↦
    ⟨hbox.psi.trans_le (hSF.psiAtSwitch t₀ ⟨ht₀, le_rfl⟩ z hz).1,
      (hSF.psiAtSwitch t₀ ⟨ht₀, le_rfl⟩ z hz).2.trans hbox.psiHi⟩
  have hsteer : 0 < (T'.pl.P (k + 1)).steer := by
    have h1 := (hψbox (f t₀) (hballz t₀ ⟨le_rfl, hτ.le⟩)).1
    have h2 : 0 < (κc * AgradOf (frameOf T b k pn Γ.box.Tera) (f t₀)) ^ (-(1 / 3 : ℝ)) :=
      Real.rpow_pos_of_pos (hAgpos _ (hballz t₀ ⟨le_rfl, hτ.le⟩)) _
    by_contra hle; push Not at hle; nlinarith [mul_nonpos_of_nonpos_of_nonneg hle h2.le]
  have hψ₀' : 0 < T'.pl.psi0 (k + 1) := by
    change 0 < (T'.pl.P (k + 1)).steer * (T'.pl.P (k + 1)).aPrev ^ (-(1 / 3 : ℝ))
    exact mul_pos hsteer (Real.rpow_pos_of_pos (T'.pl.P (k + 1)).aPrev_pos _)
  have hCof1 : ∀ (ψ₀ : ℝ) (z : E (frameOf T b k pn Γ.box.Tera)),
      Cof (frameOf T b k pn Γ.box.Tera) ψ₀ z = ψ₀ * Cof (frameOf T b k pn Γ.box.Tera) 1 z :=
    fun ψ₀ z ↦ by unfold Cof; ring
  have htkk : T.pl.tIn (k + 1) = T.pl.t k := by
    change T.pl.t (k + 1 - 1) = T.pl.t k; rw [Nat.add_sub_cancel]
  have hTk : T.pl.tIn k ≤ T.pl.t k := by
    have := hSF.frameOK.tIn_mono k (k + 1) (by omega)
    simp only [frameOf, min_eq_left (le_refl (k + 1)), min_eq_left (Nat.le_succ k)] at this
    rwa [htkk] at this
  have hCrun : ∀ t ∈ Icc (T.pl.t k) t₀, T'.pl.childC k t =
      T'.pl.psi0 (k + 1) * Cof (frameOf T b k pn Γ.box.Tera) 1 (f t) := by
    intro t ht
    have h :=
      (historyOf_reads T T' b k pn Γ.box.Tera t (by rw [htkk]; exact ht.1) (hTk.trans ht.1)).2.2.2
    rw [← hist t ⟨htk0.trans ht.1, ht.2⟩] at h
    rw [← h, hCof1]
  set Pin : Prop := T'.pl.psi0 (k + 1) * Cof (frameOf T b k pn Γ.box.Tera) 1 (f (t₀ + δ')) =
    Tower.TowerData.entryXOf (k + 1) * T'.pl.psi0 (k + 1)
  set ms : ℝ := if Pin then t₀ + δ' else t₀ + δ' + 1 with hmsdef
  have hms_ge : t₀ + δ' ≤ ms := by rw [hmsdef]; split_ifs <;> linarith
  have hmsA : ms ≤ t₀ ∨ T'.pl.manStart (k + 1) ≤ t₀ → ms = T'.pl.manStart (k + 1) := fun h ↦ by
    grind
  obtain ⟨T'', hP1, hPm, hPall, hbase'', ht'', htk1'', hms'', -, -, hagr'', hB'', hruns, hhist,
      hrep, hψle, hψf, hψC'', hψrate, -, hends,
    hgeom, hSold, hSnew, hkc, hreal, hsteer'', hnodeK, husesK, hregO, hfreeO,
      hcwtO⟩ := local_step_repack_core Cg Kop hK χ₀ hχ ηc T T' b hηb k pn c Γ t₀ δ' ht₀ hδ hδr
      hrun hB' hSF.toStepFactsCore (by rw [(hagr.pl.times 1 hk).2]; exact hSF.manStart1.trans ht₀)
        (lawU (frameOf T b k pn Γ.box.Tera) pd Γ.RJ) Lφ Mφ hφ hcompat f hadm hode hψC
      (fun t ht ↦ ⟨fun i ↦ ((hclamp t ht).1 i).2,
        lt_trans (by norm_num) (hSF.sigW_ok t₀ ⟨ht₀, le_rfl⟩ (f t) (hball t ht))⟩) hslice hfree ms
        hmsA hmsle (Or.inr ⟨hχ0, hms_ge⟩) hcwOK
  have hRJpos : 0 < Γ.RJ := by
    have h := (norm_nonneg _).trans ((hSF.gradJ (T.pl.t k) ⟨le_rfl, ht₀⟩ ⟨0, by omega⟩).2)
    linarith [hSF.ρ_pos]
  have hψ₀'' : T''.pl.psi0 (k + 1) = T'.pl.psi0 (k + 1) := by
    change (T''.pl.P (k + 1)).psi0 = (T'.pl.P (k + 1)).psi0; rw [hP1, hSF.pn_eq]
  have hψ₀''pos : 0 < T''.pl.psi0 (k + 1) := by rw [hψ₀'']; exact hψ₀'
  have hlawU : ∀ t, t ≤ t₀ + δ' →
      ∀ (z : E (frameOf T b k pn Γ.box.Tera)) (J D : Fin ((frameOf T b k pn Γ.box.Tera).k + 1) →
        (R2 →L[ℝ] R2)),
      lawU (frameOf T b k pn Γ.box.Tera) pd Γ.RJ t z J D =
        lawW (frameOf T b k pn Γ.box.Tera) Γ.RJ t z J D := fun t ht z J D ↦
    local_step_repack_aux_lawU_le (frameOf T b k pn Γ.box.Tera) pd Γ.RJ hsv hϖ0.le t
      (by linarith) z J D
  have hFψ : ∀ t ∈ Icc t₀ (t₀ + δ'),
      rateOf (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
        (lawU (frameOf T b k pn Γ.box.Tera) pd Γ.RJ) t₀ (rateHist T') f t = -(T''.StrueR k t) := by
    intro t ht
    have h1 : HasDerivWithinAt (fun r ↦ (f r).1)
        (rateMap (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
          (lawU (frameOf T b k pn Γ.box.Tera) pd Γ.RJ) f
          (rateOf (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
            (lawU (frameOf T b k pn Γ.box.Tera) pd Γ.RJ) t₀ (rateHist T') f) t) (Icc t₀
            (t₀ + δ')) t := by
      exact (ContinuousLinearMap.fst ℝ ℝ _).hasFDerivAt.comp_hasDerivWithinAt t (hode t ht)
    have h2 : HasDerivWithinAt (fun r ↦ (f r).1)
        (rateOf (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
          (lawU (frameOf T b k pn Γ.box.Tera) pd Γ.RJ) t₀ (rateHist T') f t) (Icc t₀ (t₀ + δ')) t :=
      ((hψrate t ht).hasDerivWithinAt).congr (fun r hr ↦
        (hψf r ⟨(hSF.tk_nonneg.trans ht₀).trans hr.1, hr.2⟩).symm)
        (hψf t ⟨(hSF.tk_nonneg.trans ht₀).trans ht.1, ht.2⟩).symm
    have heq := (uniqueDiffOn_Icc hτ t ht).eq_deriv _ h2 h1
    rw [heq] at ⊢
    have hυ : rateOf (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
        (lawU (frameOf T b k pn Γ.box.Tera) pd Γ.RJ) t₀ (rateHist T') f t =
        lawW (frameOf T b k pn Γ.box.Tera) Γ.RJ t (f t)
          (siteGrads (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ) f
            (rateOf (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
              (lawU (frameOf T b k pn Γ.box.Tera) pd Γ.RJ) t₀ (rateHist T') f) t)
          (nodeGrads (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ) f
            (rateOf (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
              (lawU (frameOf T b k pn Γ.box.Tera) pd Γ.RJ) t₀ (rateHist T') f) t) := by
      rw [heq]; exact hlawU t ht.2 _ _ _
    rw [← heq]
    have hσ := hSF.sigW_ok t₀ ⟨ht₀, le_rfl⟩ (f t) (hball t ht)
    have hrel := local_step_repack_window_aux_lawW_rel (frameOf T b k pn Γ.box.Tera) Γ.RJ t (f t)
      (siteGrads (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ) f
        (rateOf (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
          (lawU (frameOf T b k pn Γ.box.Tera) pd Γ.RJ) t₀ (rateHist T') f) t)
      (nodeGrads (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ) f
        (rateOf (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
          (lawU (frameOf T b k pn Γ.box.Tera) pd Γ.RJ) t₀ (rateHist T') f) t) hRJpos hσ (fun i ↦
        ((hclamp t ht).1 i).2)
    rw [← hυ] at hrel
    have hsol := local_step_repack_window_aux_solve (frameOf T b k pn Γ.box.Tera) (f t) _
      (local_step_repack_window_aux_n_ne _ _ hσ) hrel (hSnew t ht)
    linear_combination hsol
  have hC1lt : ∀ t ∈ Icc (T.pl.t k) (t₀ + δ'), t < ms → Cof (frameOf T b k pn Γ.box.Tera) 1 (f t) <
      Tower.TowerData.entryXOf (k + 1) := by
    intro t ht hlt
    by_cases hle : t ≤ t₀
    · have h := h7' hk t ⟨ht.1, hle⟩ (hle.trans_lt hA)
      rw [hCrun t ⟨ht.1, hle⟩] at h
      nlinarith
    · push Not at hle
      rcases lt_or_eq_of_le ht.2 with hlt' | heq
      · have h := hwin hpdA t ⟨hle.le, hlt'⟩; nlinarith
      · subst heq
        have hnp : ¬ Pin := fun hp ↦ by rw [hmsdef, ite_eq_left hp] at hlt; exact lt_irrefl _ hlt
        have hle' := hwinEnd hpdA
        have hne : T'.pl.psi0 (k + 1) * Cof (frameOf T b k pn Γ.box.Tera) 1 (f (t₀ + δ')) ≠
            Tower.TowerData.entryXOf (k + 1) * T'.pl.psi0 (k + 1) := hnp
        have hlt2 := lt_of_le_of_ne hle' hne
        nlinarith
  have hPin_of : ms ≤ t₀ + δ' → Pin := fun h ↦ by
    by_contra hp; rw [hmsdef, ite_eq_right hp] at h; linarith
  have hC1eq : Pin → Cof (frameOf T b k pn Γ.box.Tera) 1 (f (t₀ + δ')) =
      Tower.TowerData.entryXOf (k + 1) := fun hp ↦ by
    have h : T'.pl.psi0 (k + 1) * Cof (frameOf T b k pn Γ.box.Tera) 1 (f (t₀ + δ')) =
        Tower.TowerData.entryXOf (k + 1) * T'.pl.psi0 (k + 1) := hp
    field_simp at h
    linarith [h, mul_comm (T'.pl.psi0 (k + 1)) (Cof (frameOf T b k pn Γ.box.Tera) 1 (f (t₀ + δ')))]
  have hmsτ : Pin → T''.pl.manStart (k + 1) = t₀ + δ' := fun hp ↦ by
    rw [hms'', hmsdef, ite_eq_left hp]
  refine ⟨T'', ⟨hagr'', by rw [hP1], by rw [hP1, ← hSF.pn_eq]; exact hst', by linarith, ?_,
    fun h ↦ absurd h (not_lt.2 htk1''), by rw [hP1], by rw [hP1], ?_, ?_, ?_, ?_, hψC'',
    ⟨hends.2.1, hends.1, hends.2.2⟩, hkc, ?_, hsteer'', hreal, hnodeK, husesK⟩, hB'', hruns, hrep,
      ?_, hregO, hfreeO,
    fun h ↦ by rw [hms''] at h ⊢; rw [hmsdef] at h ⊢; split_ifs at h ⊢ <;> linarith,
      hcwtO, htk1'', hPall⟩
  · rw [hms'']; exact lt_of_lt_of_le (ht₀.trans_lt hτ) hms_ge
  · rw [(hgeom (T.pl.t k) ⟨le_rfl, ht₀.trans hτ.le⟩).2.2.2]
    have h := h6'; rw [hCrun _ ⟨le_rfl, ht₀⟩] at h
    have hC : Cof (frameOf T b k pn Γ.box.Tera) 1 (f (T.pl.t k)) =
        -Tower.TowerData.entryXOf (k + 1) := by
      have :=
        mul_left_cancel₀ hψ₀'.ne'
            (h.trans (by ring : -(Tower.TowerData.entryXOf (k + 1) * T'.pl.psi0 (k + 1)) =
        T'.pl.psi0 (k + 1) * -Tower.TowerData.entryXOf (k + 1)))
      exact this
    rw [hC]; ring
  · intro _ t' ht' hlt
    rw [(hgeom t' ht').2.2.2, hms''] at *
    have := hC1lt t' ht' (by rwa [hms''] at hlt)
    nlinarith [hψ₀''pos]
  · intro hle
    rw [hms''] at hle
    have hp := hPin_of hle
    rw [hmsτ hp, (hgeom (t₀ + δ') ⟨ht₀.trans hτ.le, le_rfl⟩).2.2.2, hC1eq hp]; ring
  · intro t' ht'
    have hmin : min (t₀ + δ') (T''.pl.manStart (k + 1)) = t₀ + δ' := by
      rw [hms'']; exact min_eq_left hms_ge
    rw [hmin] at ht' ⊢
    by_cases hlt : t' < t₀
    · have hmin' : min t₀ (T'.pl.manStart (k + 1)) = t₀ := min_eq_left hA.le
      have h := h9' t' (by rw [hmin']; exact ⟨ht'.1, hlt.le⟩)
      rw [hmin'] at h
      have h1 : HasDerivWithinAt T'.pl.ψ (-(T'.StrueR k t')) (Icc (T.pl.t k) (t₀ + δ')) t' :=
        h.mono_of_mem_nhdsWithin (mem_nhdsWithin_iff_exists_mem_nhds_inter.2
          ⟨Iio t₀, Iio_mem_nhds hlt, fun y hy ↦ ⟨hy.2.1, le_of_lt hy.1⟩⟩)
      have hev : T''.pl.ψ =ᶠ[𝓝[Icc (T.pl.t k) (t₀ + δ')] t'] T'.pl.ψ :=
        Filter.eventually_of_mem (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hlt)) fun y hy ↦
          hψle y (le_of_lt hy)
      rw [hSold t' ⟨ht'.1, hlt.le⟩]
      exact h1.congr_of_eventuallyEq hev (hψle t' hlt.le)
    · push Not at hlt
      rw [← hFψ t' ⟨hlt, ht'.2⟩]
      exact (hψrate t' ⟨hlt, ht'.2⟩).hasDerivWithinAt
  · intro hle
    rw [hms''] at hle
    have hp := hPin_of hle
    have hmτ := hmsτ hp
    have hle1 : T''.pl.psi0 (k + 1) ≤ 1 := by
      rw [hψ₀'']; exact hSF.psi_box.2.trans hbox.psiHi
    obtain ⟨pe, C, SD, hE, hC0, hpe0⟩ :=
      BoussinesqBlowup.Evolution.Tower.local_step_repack_aux_fakeExc (T''.pl.psi0 (k + 1))
      (Tower.TowerData.entryXOf (k + 1)) c.D hψ₀''pos hle1 (by rw [hX])
    refine ⟨T''.pl.ψ, pe, C, SD, rfl, fun t' _ ↦
        BoussinesqBlowup.Evolution.Tower.initial_partialRun_aux_hasDerivWithinAt _ _
      (by rw [hmτ]; exact subsingleton_Icc_of_ge le_rfl) _, hE, fun t' ht' ↦ ?_⟩
    rw [hmτ] at ht'
    obtain rfl : t' = t₀ + δ' := le_antisymm ht'.2 ht'.1
    have hslow : T''.pl.slow k (t₀ + δ') = 0 := by
      unfold Tower.TowerData.slow; rw [hmτ, sub_self, mul_zero]
    rw [hslow, hC0, hpe0, add_zero, (hgeom (t₀ + δ') ⟨ht₀.trans hτ.le, le_rfl⟩).2.2.2, hC1eq hp]
    exact ⟨by ring, rfl⟩
  · by_cases hp : Pin
    · exact Or.inr (Or.inl (hmsτ hp).symm)
    · rcases hend with h | ⟨-, h⟩ | ⟨h, -⟩ | ⟨h, -⟩
      · exact Or.inl h
      · exact absurd h hp
      · exact absurd h (not_le.2 hpdA)
      · exfalso
        have h1 : 1 ≤ pd.varpi * (pd.tCross - pd.manStart) := hsv
        have h2 : pd.varpi * (pd.tCross - pd.manStart) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos hϖ0.le (by linarith only [h, hpdA])
        exact absurd (h1.trans h2) (by norm_num)

/-- `Cof ψ₀ z = ψ₀ Cof 1 z`. -/
theorem local_step_repack_man_crossed_aux_Cof_oneR {g : RingGeom} (F : Frame g) (ψ₀ : ℝ) (z : E F) :
    Cof F ψ₀ z = ψ₀ * Cof F 1 z := by
  unfold Cof; ring

/-- Repacking in the manoeuvre after the crossing. -/
theorem local_step_repack_man_crossed {g : RingGeom} {κc : ℝ} {Pr : Profiles} (Cg : ℝ → ℝ)
    (Kop : (R2 → ℝ) → R2 → R2) (hK : Ring3D.KaxiFacts g.r₀ Kop) (χ₀ : R2 → ℝ)
    (hχ : Layer.IsCorrectorBumpN g χ₀) (ηc : ℝ → ℝ) (T T' : Tower.TowerData g κc Pr)
    (b : Tower.RingBaseParams g) (hηb : ∀ s : ℝ, 0 ≤ s → b.η s = ηc (s / g.R₀)) (k : ℕ)
    (pn : LayerParams) (c : Tower.ControlMember Tower.flatScheme) (Γ : StepConsts k) (t₀ η δ' : ℝ)
    (hδ : 0 < δ') (hδη : δ' ≤ η)
    (ht₀ : T.pl.t k ≤ t₀) (hroom : t₀ + η ≤ Γ.box.Tera)
    (hrun : T.IsPartialRun (Tower.PDEIface.ofPDE g κc Pr Kop hK χ₀ hχ ηc b) Kop T' k c
      pn.β pn.Λ pn.aPrev t₀) (hB' : T'.BaseOKRing Cg b)
    (hSF : StepFactsCore Kop χ₀ hχ T T' b k pn c t₀ Γ) (hms1 : T'.pl.manStart 1 ≤ t₀)
    (pd : PhaseData) (hpd : pd.InBox Γ.box)
    (hsv : 1 ≤ svOf pd) (hcons : PhaseConsistent T' k c t₀ η Γ.box pd)
    (f : ℝ → E (frameOf T b k pn Γ.box.Tera))
    (Lφ Mφ : ℝ)
    (hφ : LawReg (frameOf T b k pn Γ.box.Tera) (lawU (frameOf T b k pn Γ.box.Tera) pd Γ.RJ)
      Γ.box.Tera Γ.R Γ.γ Γ.c Γ.r₀ Lφ Mφ)
    (hcompat : rateHist T' t₀ =
      rateMap (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
      (lawU (frameOf T b k pn Γ.box.Tera) pd Γ.RJ)
      (historyOf T T' b k pn Γ.box.Tera) (rateHist T') t₀)
    (hadm : Kit.VolterraAdm 0 t₀ (t₀ + δ') (historyOf T T' b k pn Γ.box.Tera)
      (Region (frameOf T b k pn Γ.box.Tera) Γ.R Γ.γ Γ.c Γ.r₀) f)
    (hball : ∀ t ∈ Icc t₀ (t₀ + δ'), f t ∈ closedBall ((historyOf T T' b k pn Γ.box.Tera) t₀) Γ.r)
    (hode : ∀ t ∈ Icc t₀ (t₀ + δ'),
      HasDerivWithinAt f (G (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
        (lawU (frameOf T b k pn Γ.box.Tera) pd Γ.RJ) (Tower.TowerData.cwt T') t₀ (rateHist T') t f)
      (Icc t₀ (t₀ + δ')) t)
    (hψC : ContDiffOn ℝ ∞ (fun t ↦ (f t).1) (Icc 0 (t₀ + δ')))
    (hclamp : ClampsInactive (frameOf T b k pn Γ.box.Tera) Kop Pr κc
      (recipeOps g Pr κc χ₀ hχ) pd Γ.RJ f
      (rateOf (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
        (lawU (frameOf T b k pn Γ.box.Tera) pd Γ.RJ) t₀ (rateHist T') f) t₀ (t₀ + δ'))
    (hslice : ∀ n, n ≤ k + 1 → ∀ t ∈ Icc t₀ (t₀ + δ'), ∀ q : Fin 2,
      ContDiffOn ℝ ∞ (fun x ↦
        (bg (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ) f
          (rateOf (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
            (lawU (frameOf T b k pn Γ.box.Tera) pd Γ.RJ) t₀ (rateHist T') f) n).U t x q)
        (Metric.ball 0 (g.r₀ / 2)))
    (hfree : ∀ j, k + 2 ≤ j → ∀ t, T.pl.t k < t → t ≤ t₀ → T'.node j t = T'.xc t)
    (hmsle : ∀ m, 1 ≤ m → m ≤ k → T'.pl.manStart m ≤ t₀)
    (hcwOK : CentreWeightOK (Tower.TowerData.cwt T'))
    (hCdot : ∀ t ∈ Icc t₀ (t₀ + δ'), pd.tCross ≤ t →
      HasDerivWithinAt (fun t ↦ Cof (frameOf T b k pn Γ.box.Tera) pd.psi0 (f t))
        (CdotAt (frameOf T b k pn Γ.box.Tera) pd.psi0 pd.levFloor (f t)
          (nodeGrads (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ) f
            (rateOf (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
              (lawU (frameOf T b k pn Γ.box.Tera) pd Γ.RJ) t₀ (rateHist T') f) t)
            (rateOf (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
              (lawU (frameOf T b k pn Γ.box.Tera) pd Γ.RJ) t₀ (rateHist T') f t)) (Icc
            t₀ (t₀ + δ')) t)
    (hend : δ' = η ∨
      (t₀ < pd.manStart ∧ T'.pl.psi0 (k + 1) * Cof (frameOf T b k pn Γ.box.Tera) 1 (f (t₀ + δ')) =
        Tower.TowerData.entryXOf (k + 1) * T'.pl.psi0 (k + 1)) ∨
      (pd.manStart ≤ t₀ ∧ t₀ < pd.tCross ∧
        overTilt pd.psi0 (flatControl (slowOf pd (t₀ + δ')))
          (pd.psi0 * Cof (frameOf T b k pn Γ.box.Tera) 1 (f (t₀ + δ'))) = 1) ∨
      (pd.tCross ≤ t₀ ∧ t₀ + δ' = pd.tCross + pd.D / pd.varpi))
    (hB : T'.pl.manStart (k + 1) ≤ t₀) (hcr : ∃ sv : ℝ, Crossed T' k sv ∧ T'.pl.ofSlow k sv ≤ t₀) :
    ∃ T'' : Tower.TowerData g κc Pr,
      T.IsPartialRun (Tower.PDEIface.ofPDE g κc Pr Kop hK χ₀ hχ ηc b) Kop
      T'' k c pn.β pn.Λ pn.aPrev (t₀ + δ') ∧ T''.BaseOKRing Cg b ∧ RunsAgreeUpTo T'' T' k t₀ ∧
      RingRepack (frameOf T b k pn Γ.box.Tera) T' T'' f
        (rateOf (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
          (lawU (frameOf T b k pn Γ.box.Tera) pd Γ.RJ) t₀ (rateHist T') f)
        t₀ (t₀ + δ') ∧
      (δ' = η ∨ SwitchAt T'' k c (t₀ + δ')) ∧
      (T'.RunRegular k t₀ → PathClass (frameOf T b k pn Γ.box.Tera) ⊤ f (t₀ + δ') →
        ContDiffOn ℝ ∞ (rateOf (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
          (lawU (frameOf T b k pn Γ.box.Tera) pd Γ.RJ) t₀ (rateHist T') f) (Icc 0 (t₀ + δ')) →
        T''.RunRegular k (t₀ + δ')) ∧
      (∀ j, k + 2 ≤ j → ∀ t, T.pl.t k < t → t ≤ t₀ + δ' → T''.node j t = T''.xc t) ∧
      (t₀ + δ' < T''.pl.manStart (k + 1) → t₀ + δ' + 1 ≤ T''.pl.manStart (k + 1)) ∧
      (∀ m, m ≤ k + 1 → ∀ t ∈ Icc 0 (t₀ + δ'), Tower.TowerData.cwt T'' m t =
        Tower.TowerData.cwt T' m t) ∧
      t₀ + δ' ≤ T''.pl.t (k + 1) ∧ T''.pl.P = T'.pl.P := by
  have hmono : T.pl.t (k - 1) ≤ T.pl.t k := hSF.tmono
  have hOK := hSF.boxOK
  have hδr : t₀ + δ' ≤ Γ.box.Tera := by linarith
  set ms := T'.pl.manStart (k + 1) with hms_def
  have hlt : T.pl.t k < ms := hrun.2.2.2.2.1
  have htk' : T'.pl.t k = T.pl.t k := (hrun.1.pl.times k le_rfl).1
  have htk1' : T'.pl.t (k - 1) = T.pl.t (k - 1) := (hrun.1.pl.times (k - 1) (Nat.sub_le k 1)).1
  have hψpd : pd.psi0 = (T'.pl.psi0 (k + 1)) := hcons.psi0 hB
  have hϖpd : pd.varpi = T'.pl.varpiS k := hcons.varpi hB
  have hmanpd : pd.manStart = ms := hcons.man_begun hB
  have hDpd : pd.D = c.D := hcons.D
  obtain ⟨hCfl, hChi, hlevf⟩ := hcons.clamps
  have hϖ : 0 < T'.pl.varpiS k := by rw [← hϖpd]; exact lt_of_lt_of_le hOK.varpi hpd.varpi.1
  have hψpos : 0 < (T'.pl.psi0 (k + 1)) := by rw [← hψpd]; exact lt_of_lt_of_le hOK.psi hpd.psi.1
  have hψlt : (T'.pl.psi0 (k + 1)) < Real.pi / 2 := by
    rw [← hψpd]; linarith [hpd.psi.2, hOK.psiHi, Real.pi_gt_three]
  have hDpos : 0 < c.D := c.pos
  have hslow_eq : ∀ u, T'.pl.slow k u = T'.pl.varpiS k * (u - ms) := by
    intro u; unfold Tower.TowerData.slow Tower.TowerData.varpiS; ring
  have hso : ∀ s, T'.pl.slow k (T'.pl.ofSlow k s) = s := by
    intro s; rw [hslow_eq]; unfold Tower.TowerData.ofSlow
    rw [show T'.pl.manStart (k + 1) + s / T'.pl.varpiS k - ms =
        s / T'.pl.varpiS k by rw [hms_def]; ring,
      mul_div_cancel₀ _ hϖ.ne']
  have hos : ∀ u, T'.pl.ofSlow k (T'.pl.slow k u) = u := by
    intro u
    rw [hslow_eq]
    unfold Tower.TowerData.ofSlow
    rw [mul_div_cancel_left₀ _ hϖ.ne', hms_def]
    ring
  have hofSlow_ge : ∀ s, 0 ≤ s → ms ≤ T'.pl.ofSlow k s := by
    intro s hs; unfold Tower.TowerData.ofSlow; have := div_nonneg hs hϖ.le; rw [hms_def]; linarith
  have hofSlow_mono : ∀ s s', s ≤ s' → T'.pl.ofSlow k s ≤ T'.pl.ofSlow k s' := by
    intro s s' h; unfold Tower.TowerData.ofSlow; have :=
      div_le_div_of_nonneg_right h hϖ.le; linarith
  have hslow_mono : ∀ a b, a ≤ b → T'.pl.slow k a ≤ T'.pl.slow k b := by
    intro a b hab; rw [hslow_eq, hslow_eq]; exact mul_le_mul_of_nonneg_left (by linarith) hϖ.le
  have hslowOf : ∀ u, slowOf pd u = T'.pl.slow k u := by
    intro u; unfold Evolution.Tower.slowOf; rw [hϖpd, hmanpd, hslow_eq]
  obtain ⟨sv, hcrv, hsvle⟩ := hcr
  obtain ⟨ψref, pe, C, SD, h0, hder, hexc, hC⟩ := hrun.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hB
  have hexc' : ∃ sv' σv : ℝ, 0 < sv' ∧
      (∀ s ∈ Ico 0 sv', overTilt (T'.pl.psi0 (k + 1)) (flatControl s) (C s) < 1) ∧
      overTilt (T'.pl.psi0 (k + 1)) (flatControl sv') (C sv') = 1 ∧
      HasDerivWithinAt (fun s ↦ overTilt (T'.pl.psi0 (k + 1)) (flatControl s) (C s)) σv
        (Iic sv') sv' ∧
      (∀ s, 0 ≤ s → pe s = (T'.pl.psi0 (k + 1)) * flatRealizedControl
        (T'.pl.psi0 (k + 1)) σv c.D sv' C s) ∧ SD = sv' + c.D := hexc
  obtain ⟨sv', σv, hsv'0, hb', h1', hd', hpe, _⟩ := hexc'
  have hCC : ∀ s, 0 ≤ s → T'.pl.ofSlow k s ≤ t₀ → C s = T'.pl.childC k (T'.pl.ofSlow k s) := by
    intro s hs hst
    have := (hC (T'.pl.ofSlow k s) ⟨hofSlow_ge s hs, hst⟩).1
    rwa [hso] at this
  have hsv_eq : sv' = sv := by
    rcases lt_trichotomy sv' sv with h | h | h
    · have a := hcrv.2.1 sv' ⟨hsv'0.le, h⟩
      rw [← hCC sv' hsv'0.le ((hofSlow_mono _ _ h.le).trans hsvle)] at a
      linarith [h1']
    · exact h
    · have a := hb' sv ⟨hcrv.1.le, h⟩
      rw [hCC sv hcrv.1.le hsvle] at a
      linarith [hcrv.2.2]
  subst hsv_eq
  have hslope : HasDerivWithinAt (fun s ↦
      overTilt (T'.pl.psi0 (k + 1)) (flatControl s) (T'.pl.childC k (T'.pl.ofSlow k s)))
      σv (Iic sv') sv' := by
    refine hd'.congr_of_eventuallyEq ?_ (by rw [← hCC sv' hsv'0.le hsvle])
    have hmem : Ioc 0 sv' ∈ 𝓝[Iic sv'] sv' := Ioc_mem_nhdsLE hsv'0
    filter_upwards [hmem] with s hs
    rw [hCC s hs.1.le ((hofSlow_mono _ _ hs.2).trans hsvle)]
  obtain ⟨htCross, hsigv⟩ := hcons.crossed sv' σv hcrv hsvle hslope
  have hsv1 : 1 ≤ sv' := hSF.svCoast sv' hcrv hsvle
  have hsvslow : sv' ≤ T'.pl.slow k t₀ := by have := hslow_mono _ _ hsvle; rwa [hso] at this
  have hsvOf : svOf pd = sv' := by
    unfold Evolution.Tower.svOf; rw [hϖpd, htCross, hmanpd, ← hslow_eq, hso]
  obtain ⟨T'', hP1, hPm, hPall, hbase, ht, htk1'', hms'', -, -, hagT, hBOK, hagree, -, hrep, hψold,
      hψf, hψC'', hψder, -, hends, hgeo,
    hSold, hSnew, hkc, hreal, hsteer'', hnodeK, husesK, hregO, hfreeO, hcwtO⟩ :=
    local_step_repack_core Cg Kop hK χ₀ hχ ηc T T' b hηb k pn c Γ t₀ δ' ht₀ hδ hδr hrun hB' hSF hms1
      (lawU (frameOf T b k pn Γ.box.Tera) pd Γ.RJ) Lφ Mφ hφ hcompat f hadm hode hψC
      (fun t ht ↦ ⟨fun i ↦ ((hclamp t ht).1 i).2,
        lt_trans (by norm_num) (hSF.sigW_ok t₀ ⟨ht₀, le_rfl⟩ (f t) (hball t ht))⟩) hslice hfree
      ms (fun _ ↦ rfl) hmsle (Or.inl ⟨hms_def, hB⟩) hcwOK
  have hRJpos : 0 < Γ.RJ := by
    have h := (norm_nonneg _).trans ((hSF.gradJ (T.pl.t k) ⟨le_rfl, ht₀⟩ ⟨0, by omega⟩).2)
    linarith [hSF.ρ_pos]
  set υ : ℝ → ℝ := rateOf (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
      (lawU (frameOf T b k pn Γ.box.Tera) pd Γ.RJ) t₀ (rateHist T') f
  have hτ' : t₀ < t₀ + δ' := by linarith
  have hrate : ∀ t ∈ Icc t₀ (t₀ + δ'), υ t = lawU (frameOf T b k pn Γ.box.Tera) pd Γ.RJ t (f t)
        (siteGrads (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ) f υ t)
          (nodeGrads (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ) f υ t) := by
    intro t ht
    have h1 : HasDerivWithinAt (fun r ↦ (f r).1)
        (rateMap (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
          (lawU (frameOf T b k pn Γ.box.Tera) pd Γ.RJ) f υ t) (Icc t₀ (t₀ + δ')) t := by
      exact (ContinuousLinearMap.fst ℝ ℝ _).hasFDerivAt.comp_hasDerivWithinAt t (hode t ht)
    have h2 : HasDerivWithinAt (fun r ↦ (f r).1) (υ t) (Icc t₀ (t₀ + δ')) t :=
      ((hψder t ht).hasDerivWithinAt).congr (fun r hr ↦
        (hψf r ⟨(hSF.tk_nonneg.trans ht₀).trans hr.1, hr.2⟩).symm)
        (hψf t ⟨(hSF.tk_nonneg.trans ht₀).trans ht.1, ht.2⟩).symm
    exact (uniqueDiffOn_Icc hτ' t ht).eq_deriv _ h2 h1
  obtain ⟨Epsi, _, _, Eslow, EofSlow, _, EchildC, ExiN⟩ :=
    Evolution.Tower.local_step_repack_man_crossed_aux_agree T''.pl T'.pl k t₀ hagree.1
      (hP1.trans hSF.pn_eq.symm) hPm hbase ht hms'' (by rw [htk', htk1']; exact hmono)
      (by rw [htk']; exact hlt.le) hB
  rw [htk'] at EchildC ExiN
  have hwin' : ms ∈ Icc (T.pl.t k) t₀ := ⟨hlt.le, hB⟩
  have hman : ∃ ψref'' pe'' C'' : ℝ → ℝ, ∃ SD'' : ℝ,
      ψref'' (T''.pl.manStart (k + 1)) = T''.pl.ψ (T''.pl.manStart (k + 1)) ∧
      (∀ t' ∈ Icc (T''.pl.manStart (k + 1)) (t₀ + δ'),
        HasDerivWithinAt ψref'' (-(T''.StrueR k t')) (Icc (T''.pl.manStart (k + 1)) (t₀ + δ')) t') ∧
      Tower.flatScheme.IsExcursion (T''.pl.psi0 (k + 1)) c.D pe'' C'' SD'' ∧
      (∀ t' ∈ Icc (T''.pl.manStart (k + 1)) (t₀ + δ'), C'' (T''.pl.slow k t') = T''.pl.childC k t' ∧
        T''.pl.ψ t' = ψref'' t' + pe'' (T''.pl.slow k t')) := by
    have hu0D : ReducedSystem.u0 ≤ c.D := by
      have h := c.lo; rw [Tower.flatScheme.u0_eq] at h; norm_num [ReducedSystem.u0] at h ⊢; linarith
    let Cx : ℝ → ℝ := fun s ↦ if s ≤ T'.pl.slow k t₀ then C s else
      Cof (frameOf T b k pn Γ.box.Tera) (T'.pl.psi0 (k + 1)) (f (T'.pl.ofSlow k s))
    let pex : ℝ → ℝ := fun s ↦
         (T'.pl.psi0 (k + 1)) * flatRealizedControl (T'.pl.psi0 (k + 1)) σv c.D sv' Cx s
    let ψrx : ℝ → ℝ := fun t ↦ if t ≤ t₀ then ψref t else T''.pl.ψ t - pex (T'.pl.slow k t)
    have hCx_le : ∀ s, s ≤ T'.pl.slow k t₀ → Cx s = C s := fun s hs ↦ by
      simp only [Cx, ite_eq_left hs]
    have hCx_gt : ∀ s, T'.pl.slow k t₀ < s →
        Cx s = Cof (frameOf T b k pn Γ.box.Tera) (T'.pl.psi0 (k + 1)) (f (T'.pl.ofSlow k s)) :=
      fun s hs ↦ by simp only [Cx, ite_eq_right (not_le.mpr hs)]
    have hpex_old : ∀ s, 0 ≤ s → s ≤ T'.pl.slow k t₀ → pex s = pe s := by
      intro s hs0 hs
      change (T'.pl.psi0 (k + 1)) * flatRealizedControl (T'.pl.psi0 (k + 1)) σv c.D sv' Cx s = pe s
      rw [hpe s hs0]
      unfold flatRealizedControl; rw [hCx_le s hs]
    have hreads0 := historyOf_reads T T' b k pn Γ.box.Tera t₀
        (by unfold Tower.TowerData.tIn; simpa using ht₀)
      (by unfold Tower.TowerData.tIn; exact hmono.trans ht₀)
    have hf0 : f t₀ = historyOf T T' b k pn Γ.box.Tera t₀ :=
      hadm.hist t₀ ⟨by linarith [hSF.tk_nonneg], le_rfl⟩
    have hCf : ∀ t ∈ Icc t₀ (t₀ + δ'), Cx (T'.pl.slow k t) =
        Cof (frameOf T b k pn Γ.box.Tera) (T'.pl.psi0 (k + 1)) (f t) := by
      intro t ht
      have hs00 : 0 ≤ T'.pl.slow k t₀ := by
        rw [hslow_eq]; exact mul_nonneg hϖ.le (sub_nonneg.mpr hB)
      rcases ht.1.eq_or_lt with h | h
      · rw [← h, hCx_le _ le_rfl, hf0, hreads0.2.2.2]
        have := hCC (T'.pl.slow k t₀) hs00 (by rw [hos])
        rw [hos] at this
        exact this
      · have : T'.pl.slow k t₀ < T'.pl.slow k t := by cas
        rw [hCx_gt _ this, hos]
    have hCrd : ∀ t ∈ Icc t₀ (t₀ + δ'), Γ.box.Cfloor <
        Cof (frameOf T b k pn Γ.box.Tera) (T'.pl.psi0 (k + 1)) (f t) ∧
        Cof (frameOf T b k pn Γ.box.Tera) (T'.pl.psi0 (k + 1)) (f t) < Γ.box.Chi :=
      fun t ht ↦ hSF.reads sv' hcrv hsvle t₀ ⟨hsvle, le_rfl⟩ (f t) (hball t ht)
    have hCpos : ∀ t ∈ Icc t₀ (t₀ + δ'), 0 <
        Cof (frameOf T b k pn Γ.box.Tera) (T'.pl.psi0 (k + 1)) (f t) :=
      fun t ht ↦ hOK.C.trans (hCrd t ht).1
    have hclampC : ∀ t ∈ Icc t₀ (t₀ + δ'), clampC (frameOf T b k pn Γ.box.Tera) pd (f t) =
        Cof (frameOf T b k pn Γ.box.Tera) pd.psi0 (f t) := by
      intro t ht
      have hl := hSF.level t₀ ⟨ht₀, le_rfl⟩ (f t) (hball t ht)
      refine clampC_eq _ pd (f t) (by rw [hlevf]; exact hl.le) ?_ ?_
      · rw [hCfl, hψpd]; exact (hCrd t ht).1.le
      · rw [hChi, hψpd]; exact (hCrd t ht).2.le
    let Psi : ℝ × ℝ → ℝ := fun w ↦ pd.psi0 * (flatStep w.1 - 1) +
      pd.psi0 * flatOverTiltControl pd.psi0 pd.sigv pd.D (w.1 - svOf pd) w.2
    have hpex_new : ∀ t ∈ Icc t₀ (t₀ + δ'),
        pex (T'.pl.slow k t) = Psi (T'.pl.slow k t,
          Cof (frameOf T b k pn Γ.box.Tera) (T'.pl.psi0 (k + 1)) (f t)) := by
      intro t ht
      have hs : sv' ≤ T'.pl.slow k t := hsvslow.trans (hslow_mono _ _ ht.1)
      have hH : flatStep (T'.pl.slow k t) = 1 := flatStep_of_one_le _ (hsv1.trans hs)
      have hCne : Cof (frameOf T b k pn Γ.box.Tera) (T'.pl.psi0 (k + 1)) (f t) ≠ 0 :=
        (hCpos t ht).ne'
      change (T'.pl.psi0 (k + 1)) * flatRealizedControl (T'.pl.psi0 (k + 1)) σv c.D sv' Cx
          (T'.pl.slow k t) = pd.psi0 * (flatStep (T'.pl.slow k t) - 1) +
        pd.psi0 * flatOverTiltControl pd.psi0 pd.sigv pd.D (T'.pl.slow k t - svOf pd)
          (Cof (frameOf T b k pn Γ.box.Tera) (T'.pl.psi0 (k + 1)) (f t))
      rw [hH, sub_self, mul_zero, zero_add, hψpd, hsigv, hDpd, hsvOf]
      unfold flatRealizedControl
      rw [hCf t ht]
      split_ifs with h1 h2
      · have heq : T'.pl.slow k t = sv' := le_antisymm h1 hs
        rw [heq, sub_self, Evolution.Tower.lawU_smooth_aux_PD_nonpos (T'.pl.psi0 (k + 1)) σv c.D 0 _
            hψpos hψlt hCne le_rfl]
        change (T'.pl.psi0 (k + 1)) * flatStep sv' = (T'.pl.psi0 (k + 1)) * 1
        rw [flatStep_of_one_le _ hsv1]
      · rfl
      · push Not at h2
        rw [BoussinesqBlowup.Evolution.Tower.lawU_eq_on_phases_aux_hold
            (T'.pl.psi0 (k + 1)) σv c.D _
            _ hu0D (by linarith)]
    have hms'' : T''.pl.manStart (k + 1) = ms := hms''
    refine ⟨ψrx, pex, Cx, sv' + c.D, ?_, ?_, ?_, ?_⟩
    · rw [hms'']
      change (if ms ≤ t₀ then ψref ms else T''.pl.ψ ms - pex (T'.pl.slow k ms)) = T''.pl.ψ ms
      rw [ite_eq_left hB, hψold ms hB, h0]
    · rw [hms'']
      have hnew : ∀ t ∈ Icc t₀ (t₀ + δ'),
          HasDerivWithinAt (fun t ↦ T''.pl.ψ t - pex (T'.pl.slow k t)) (-(T''.StrueR k t))
            (Icc t₀ (t₀ + δ')) t := by
        intro t ht
        have h1 : HasDerivWithinAt T''.pl.ψ (υ t) (Icc t₀ (t₀ + δ')) t :=
          (hψder t ht).hasDerivWithinAt
        have hγ1 : HasDerivWithinAt (T'.pl.slow k) (T'.pl.varpiS k) (Icc t₀ (t₀ + δ')) t := by
          have : T'.pl.slow k = fun u ↦ T'.pl.varpiS k * (u - ms) := funext hslow_eq
          rw [this]
          have h := ((hasDerivAt_id t).sub_const ms).const_mul (T'.pl.varpiS k)
          simp only [mul_one] at h
          exact h.hasDerivWithinAt
        have hγ2 := hCdot t ht (by rw [htCross]; exact hsvle.trans ht.1)
        have hγ := hγ1.prodMk hγ2
        have hCpos' : 0 < Cof (frameOf T b k pn Γ.box.Tera) pd.psi0 (f t) := by
          rw [hψpd]; exact hCpos t ht
        have hCne : Cof (frameOf T b k pn Γ.box.Tera) pd.psi0 (f t) ≠ 0 := hCpos'.ne'
        have hΩ : IsOpen {w : ℝ × ℝ | w.2 ≠ 0} := isOpen_ne_fun continuous_snd continuous_const
        have hDne : pd.D ≠ 0 := by rw [hDpd]; exact hDpos.ne'
        have hψpd1 : 0 < pd.psi0 := by rw [hψpd]; exact hψpos
        have hψpd2 : pd.psi0 < Real.pi / 2 := by rw [hψpd]; exact hψlt
        have hmemΩ : ((T'.pl.slow k t, Cof (frameOf T b k pn Γ.box.Tera) pd.psi0 (f t)) : ℝ × ℝ) ∈
            {w : ℝ × ℝ | w.2 ≠ 0} :=
          hCne
        have hPsi :
            HasFDerivAt Psi (fderiv ℝ Psi (T'.pl.slow k t,
              Cof (frameOf T b k pn Γ.box.Tera) pd.psi0 (f t)))
            (T'.pl.slow k t, Cof (frameOf T b k pn Γ.box.Tera) pd.psi0 (f t)) :=
          ((((Evolution.Tower.lawU_smooth_aux_Psi_smooth pd hDne).differentiableOn (by simp)) _
            hmemΩ).differentiableAt
            (hΩ.mem_nhds hmemΩ)).hasFDerivAt
        have hcomp := hPsi.comp_hasDerivWithinAt t hγ
        obtain ⟨hdS, hdC⟩ := Evolution.Tower.lawU_smooth_aux_slices pd hψpd1 hψpd2 hsv hDne
            (s := T'.pl.slow k t) hCpos'
        have hval : fderiv ℝ Psi (T'.pl.slow k t, Cof (frameOf T b k pn Γ.box.Tera) pd.psi0 (f t))
            (T'.pl.varpiS k, CdotAt (frameOf T b k pn Γ.box.Tera) pd.psi0 pd.levFloor (f t)
              (nodeGrads (frameOf T b k pn Γ.box.Tera) Kop Pr κc
                (recipeOps g Pr κc χ₀ hχ) f υ t) (υ t)) =
            T'.pl.varpiS k * dPsiS pd (T'.pl.slow k t)
              (Cof (frameOf T b k pn Γ.box.Tera) pd.psi0 (f t)) +
              CdotAt (frameOf T b k pn Γ.box.Tera) pd.psi0 pd.levFloor (f t)
                (nodeGrads (frameOf T b k pn Γ.box.Tera) Kop Pr κc
                  (recipeOps g Pr κc χ₀ hχ) f υ t) (υ t) *
                dPsiC pd (T'.pl.slow k t) (Cof (frameOf T b k pn Γ.box.Tera) pd.psi0 (f t)) := by
          have e :
              ((T'.pl.varpiS k, CdotAt (frameOf T b k pn Γ.box.Tera) pd.psi0 pd.levFloor (f t)
                (nodeGrads (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ) f υ t)
                (υ t)) : ℝ × ℝ) =
              (T'.pl.varpiS k) • ((1 : ℝ), (0 : ℝ)) +
                (CdotAt (frameOf T b k pn Γ.box.Tera) pd.psi0 pd.levFloor (f t)
                  (nodeGrads (frameOf T b k pn Γ.box.Tera) Kop Pr κc
                    (recipeOps g Pr κc χ₀ hχ) f υ t) (υ t)) • ((0 : ℝ), (1 : ℝ)) := by
            norm_num
          rw [e, map_add, map_smul, map_smul, ← hdS, ← hdC, smul_eq_mul, smul_eq_mul]
        rw [hval] at hcomp
        have h2 : HasDerivWithinAt (fun u ↦ pex (T'.pl.slow k u))
            (T'.pl.varpiS k * dPsiS pd (T'.pl.slow k t)
              (Cof (frameOf T b k pn Γ.box.Tera) pd.psi0 (f t)) +
              CdotAt (frameOf T b k pn Γ.box.Tera) pd.psi0 pd.levFloor (f t)
                (nodeGrads (frameOf T b k pn Γ.box.Tera) Kop Pr κc
                  (recipeOps g Pr κc χ₀ hχ) f υ t) (υ t) *
                dPsiC pd (T'.pl.slow k t) (Cof (frameOf T b k pn Γ.box.Tera) pd.psi0 (f t))) (Icc t₀
                  (t₀ + δ')) t := by
          refine hcomp.congr (fun u hu ↦ ?_) ?_
          · change pex (T'.pl.slow k u) =
                Psi (T'.pl.slow k u, Cof (frameOf T b k pn Γ.box.Tera) pd.psi0 (f u))
            rw [hpex_new u hu, hψpd]
          · change pex (T'.pl.slow k t) =
                Psi (T'.pl.slow k t, Cof (frameOf T b k pn Γ.box.Tera) pd.psi0 (f t))
            rw [hpex_new t ht, hψpd]
        have hvalue : υ t -
            (T'.pl.varpiS k * dPsiS pd (T'.pl.slow k t)
              (Cof (frameOf T b k pn Γ.box.Tera) pd.psi0 (f t)) +
              CdotAt (frameOf T b k pn Γ.box.Tera) pd.psi0 pd.levFloor (f t)
                (nodeGrads (frameOf T b k pn Γ.box.Tera) Kop Pr κc
                  (recipeOps g Pr κc χ₀ hχ) f υ t) (υ t) *
                dPsiC pd (T'.pl.slow k t) (Cof (frameOf T b k pn Γ.box.Tera) pd.psi0 (f t))) =
                  -(T''.StrueR k t) := by
          have hcl := hclamp t ht
          have hσ := hSF.sigW_ok t₀ ⟨ht₀, le_rfl⟩ (f t) (hball t ht)
          have hn := local_step_repack_window_aux_n_ne _ _ hσ
          have hL := local_step_repack_window_aux_lawU_rel (frameOf T b k pn Γ.box.Tera)
              pd Γ.RJ t (f t)
            (siteGrads (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ) f υ t)
              (nodeGrads (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ) f υ t)
              hRJpos (fun i ↦ (hcl.1 i).2) hcl.2
          rw [← hrate t ht, hclampC t ht, hslowOf, hϖpd] at hL
          have hsol := local_step_repack_window_aux_solve (frameOf T b k pn Γ.box.Tera) (f t) _ hn
              hL (hSnew t ht)
          linear_combination hsol
        exact (h1.sub h2).congr_deriv hvalue
      have hglue := Evolution.Tower.glue_hasDerivWithinAt_Icc ψref (fun t ↦
          T''.pl.ψ t - pex (T'.pl.slow k t)) ψrx
        (fun t ↦ -(T'.StrueR k t)) (fun t ↦ -(T''.StrueR k t)) hB
          (by linarith : t₀ ≤ t₀ + δ') hder hnew
        (by
          show ψref t₀ = T''.pl.ψ t₀ - pex (T'.pl.slow k t₀)
          rw [hψold t₀ le_rfl, hpex_old _
              (by rw [hslow_eq]; exact mul_nonneg hϖ.le (by linarith)) le_rfl,
            (hC t₀ ⟨hB, le_rfl⟩).2]; ring)
        (by rw [hSold t₀ ⟨ht₀, le_rfl⟩]) (fun t ht ↦ by simp only [ψrx, ite_eq_left ht])
        (fun t ht ↦ by simp only [ψrx, ite_eq_right (not_le.mpr ht)])
      intro t' ht'
      have h := hglue t' ht'
      split_ifs at h with hle
      · rw [hSold t' ⟨hlt.le.trans ht'.1, hle⟩]; exact h
      · exact h
    · rw [Epsi]
      refine ⟨sv', σv, hsv'0, fun s hs ↦ ?_, ?_, ?_, fun s _ ↦ rfl, rfl⟩
      · rw [hCx_le s (hs.2.le.trans hsvslow)]; exact hb' s hs
      · rw [hCx_le sv' hsvslow]; exact h1'
      · exact hd'.congr (fun s hs ↦ by rw [hCx_le s (le_trans hs hsvslow)])
            (by rw [hCx_le sv' hsvslow])
    · rw [hms'', Eslow]
      intro t' ht'
      constructor
      · rcases le_or_gt t' t₀ with hle | hgt
        · rw [hCx_le _ (hslow_mono _ _ hle), (hC t' ⟨ht'.1, hle⟩).1,
              EchildC t' ⟨hlt.le.trans ht'.1, hle⟩]
        · have : T'.pl.slow k t₀ < T'.pl.slow k t' := by cas
          rw [hCx_gt _ this, hos, local_step_repack_man_crossed_aux_Cof_oneR, ← Epsi]
          exact ((hgeo t' ⟨by linarith, ht'.2⟩).2.2.2).symm
      · change T''.pl.ψ t' = (if t' ≤ t₀ then ψref t' else T''.pl.ψ t' - pex (T'.pl.slow k t')) +
            pex (T'.pl.slow k t')
        split_ifs with hle
        · rw [hψold t' hle, hpex_old _
              (by rw [hslow_eq]; exact mul_nonneg hϖ.le (by linarith [ht'.1]))
            (hslow_mono _ _ hle)]
          exact (hC t' ⟨ht'.1, hle⟩).2
        · ring
  have hcrv'' : Crossed T'' k sv' := by
    refine ⟨hcrv.1, fun s hs ↦ ?_, ?_⟩
    · rw [Epsi, EofSlow, EchildC _ ⟨(hofSlow_ge s hs.1).trans' hlt.le |> fun _ ↦
          hlt.le.trans (hofSlow_ge s hs.1),
        (hofSlow_mono _ _ hs.2.le).trans hsvle⟩]
      exact hcrv.2.1 s hs
    · rw [Epsi, EofSlow, EchildC _ ⟨hlt.le.trans (hofSlow_ge sv' hsv'0.le), hsvle⟩]; exact hcrv.2.2
  refine ⟨T'', ⟨hagT, by rw [hP1], by rw [hP1, ← hSF.pn_eq]; exact hrun.2.2.1, by linarith,
      by rw [hms'']; exact hlt,
    fun h ↦ absurd h (not_lt.2 htk1''), by rw [hP1], by rw [hP1],
    ?_, ?_, ?_, ?_, hψC'', ⟨hends.2.1, hends.1, hends.2.2⟩, hkc, fun _ ↦ hman,
    hsteer'', hreal, hnodeK, husesK⟩, hBOK, hagree, hrep, ?_, hregO, hfreeO,
    fun h ↦ absurd h (by rw [hms'']; linarith), hcwtO, htk1'', hPall⟩
  · rw [EchildC _ ⟨le_rfl, ht₀⟩, Epsi]; exact hrun.2.2.2.2.2.2.2.2.1
  · intro hk' t' ht' hlt'
    rw [hms''] at hlt'
    rw [EchildC _ ⟨ht'.1, hlt'.le.trans hB⟩, Epsi]
    exact hrun.2.2.2.2.2.2.2.2.2.1 hk' t' ⟨ht'.1, hlt'.le.trans hB⟩ hlt'
  · intro _
    rw [hms'', EchildC _ hwin', Epsi]; exact hrun.2.2.2.2.2.2.2.2.2.2.1 hB
  · rw [hms'', min_eq_right (by linarith : ms ≤ t₀ + δ')]
    intro t' ht'
    have h9 := hrun.2.2.2.2.2.2.2.2.2.2.2.1
    rw [min_eq_right hB] at h9
    have h := h9 t' ht'
    have hψeq : ∀ u ∈ Icc (T.pl.t k) ms, T''.pl.ψ u = T'.pl.ψ u :=
      fun u hu ↦ hψold u (hu.2.trans hB)
    rw [hSold t' ⟨ht'.1, ht'.2.trans hB⟩]
    exact h.congr hψeq (hψeq t' ht')
  · rcases hend with h | ⟨h, -⟩ | ⟨-, h, -⟩ | ⟨-, h⟩
    · exact Or.inl h
    · exact absurd h (by rw [hmanpd]; exact not_lt.mpr hB)
    · exact absurd h (by rw [htCross]; exact not_lt.mpr hsvle)
    · refine Or.inr (Or.inr (Or.inr ⟨sv', hcrv'', ?_⟩))
      rw [EofSlow, h, htCross, hDpd, hϖpd]
      unfold Tower.TowerData.ofSlow; rw [add_div]; ring

/-- Repacking in the manoeuvre before the crossing, while the over-tilt control stays below 1. -/
theorem local_step_repack_man_pre {g : RingGeom} {κc : ℝ} {Pr : Profiles} (Cg : ℝ → ℝ)
    (Kop : (R2 → ℝ) → R2 → R2) (hK : Ring3D.KaxiFacts g.r₀ Kop) (χ₀ : R2 → ℝ)
    (hχ : Layer.IsCorrectorBumpN g χ₀) (ηc : ℝ → ℝ) (T T' : Tower.TowerData g κc Pr)
    (b : Tower.RingBaseParams g) (hηb : ∀ s : ℝ, 0 ≤ s → b.η s = ηc (s / g.R₀)) (k : ℕ)
    (pn : LayerParams) (c : Tower.ControlMember Tower.flatScheme) (Γ : StepConsts k) (t₀ η δ' : ℝ)
    (hδ : 0 < δ') (hδη : δ' ≤ η)
    (ht₀ : T.pl.t k ≤ t₀) (hroom : t₀ + η ≤ Γ.box.Tera)
    (hrun : T.IsPartialRun (Tower.PDEIface.ofPDE g κc Pr Kop hK χ₀ hχ ηc b) Kop T' k c
      pn.β pn.Λ pn.aPrev t₀) (hB' : T'.BaseOKRing Cg b)
    (hSF : StepFactsCore Kop χ₀ hχ T T' b k pn c t₀ Γ) (hms1 : T'.pl.manStart 1 ≤ t₀)
    (hfirst : t₀ = T.pl.t k → T.SelfRun (Tower.PDEIface.ofPDE g κc Pr Kop hK χ₀ hχ ηc b) Kop k)
    (pd : PhaseData) (hpd : pd.InBox Γ.box)
    (hsv : 1 ≤ svOf pd) (hcons : PhaseConsistent T' k c t₀ η Γ.box pd)
    (f : ℝ → E (frameOf T b k pn Γ.box.Tera))
    (Lφ Mφ : ℝ)
    (hφ : LawReg (frameOf T b k pn Γ.box.Tera) (lawU (frameOf T b k pn Γ.box.Tera) pd Γ.RJ)
      Γ.box.Tera Γ.R Γ.γ Γ.c Γ.r₀ Lφ Mφ)
    (hcompat : rateHist T' t₀ =
      rateMap (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
      (lawU (frameOf T b k pn Γ.box.Tera) pd Γ.RJ)
      (historyOf T T' b k pn Γ.box.Tera) (rateHist T') t₀)
    (hadm : Kit.VolterraAdm 0 t₀ (t₀ + δ') (historyOf T T' b k pn Γ.box.Tera)
      (Region (frameOf T b k pn Γ.box.Tera) Γ.R Γ.γ Γ.c Γ.r₀) f)
    (hball : ∀ t ∈ Icc t₀ (t₀ + δ'), f t ∈ closedBall ((historyOf T T' b k pn Γ.box.Tera) t₀) Γ.r)
    (hode : ∀ t ∈ Icc t₀ (t₀ + δ'),
      HasDerivWithinAt f (G (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
        (lawU (frameOf T b k pn Γ.box.Tera) pd Γ.RJ) (Tower.TowerData.cwt T') t₀ (rateHist T') t f)
      (Icc t₀ (t₀ + δ')) t)
    (hψC : ContDiffOn ℝ ∞ (fun t ↦ (f t).1) (Icc 0 (t₀ + δ')))
    (hclamp : ClampsInactive (frameOf T b k pn Γ.box.Tera) Kop Pr κc
      (recipeOps g Pr κc χ₀ hχ) pd Γ.RJ f
      (rateOf (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
        (lawU (frameOf T b k pn Γ.box.Tera) pd Γ.RJ) t₀ (rateHist T') f) t₀ (t₀ + δ'))
    (hslice : ∀ n, n ≤ k + 1 → ∀ t ∈ Icc t₀ (t₀ + δ'), ∀ q : Fin 2,
      ContDiffOn ℝ ∞ (fun x ↦
        (bg (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ) f
          (rateOf (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
            (lawU (frameOf T b k pn Γ.box.Tera) pd Γ.RJ) t₀ (rateHist T') f) n).U t x q)
        (Metric.ball 0 (g.r₀ / 2)))
    (hfree : ∀ j, k + 2 ≤ j → ∀ t, T.pl.t k < t → t ≤ t₀ → T'.node j t = T'.xc t)
    (hmsle : ∀ m, 1 ≤ m → m ≤ k → T'.pl.manStart m ≤ t₀)
    (hcwOK : CentreWeightOK (Tower.TowerData.cwt T'))
    (hCdot : ∀ t ∈ Icc t₀ (t₀ + δ'), pd.tCross ≤ t →
      HasDerivWithinAt (fun t ↦ Cof (frameOf T b k pn Γ.box.Tera) pd.psi0 (f t))
        (CdotAt (frameOf T b k pn Γ.box.Tera) pd.psi0 pd.levFloor (f t)
          (nodeGrads (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ) f
            (rateOf (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
              (lawU (frameOf T b k pn Γ.box.Tera) pd Γ.RJ) t₀ (rateHist T') f) t)
            (rateOf (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
              (lawU (frameOf T b k pn Γ.box.Tera) pd Γ.RJ) t₀ (rateHist T') f t)) (Icc
            t₀ (t₀ + δ')) t)
    (hwin : t₀ < pd.manStart → ∀ t ∈ Ico t₀ (t₀ + δ'),
      T'.pl.psi0 (k + 1) * Cof (frameOf T b k pn Γ.box.Tera) 1 (f t) <
        Tower.TowerData.entryXOf (k + 1) * T'.pl.psi0 (k + 1))
    (hnocross : pd.manStart ≤ t₀ → t₀ < pd.tCross → ∀ t ∈ Ico t₀ (t₀ + δ'),
      overTilt pd.psi0 (flatControl (slowOf pd t))
        (pd.psi0 * Cof (frameOf T b k pn Γ.box.Tera) 1 (f t)) < 1)
    (hwinEnd : t₀ < pd.manStart →
      T'.pl.psi0 (k + 1) * Cof (frameOf T b k pn Γ.box.Tera) 1 (f (t₀ + δ')) ≤
        Tower.TowerData.entryXOf (k + 1) * T'.pl.psi0 (k + 1))
    (hnocrossEnd : pd.manStart ≤ t₀ → t₀ < pd.tCross →
      overTilt pd.psi0 (flatControl (slowOf pd (t₀ + δ')))
        (pd.psi0 * Cof (frameOf T b k pn Γ.box.Tera) 1 (f (t₀ + δ'))) ≤ 1)
    (hend : δ' = η ∨
      (t₀ < pd.manStart ∧ T'.pl.psi0 (k + 1) * Cof (frameOf T b k pn Γ.box.Tera) 1 (f (t₀ + δ')) =
        Tower.TowerData.entryXOf (k + 1) * T'.pl.psi0 (k + 1)) ∨
      (pd.manStart ≤ t₀ ∧ t₀ < pd.tCross ∧
        overTilt pd.psi0 (flatControl (slowOf pd (t₀ + δ')))
          (pd.psi0 * Cof (frameOf T b k pn Γ.box.Tera) 1 (f (t₀ + δ'))) = 1) ∨
      (pd.tCross ≤ t₀ ∧ t₀ + δ' = pd.tCross + pd.D / pd.varpi))
    (hB : T'.pl.manStart (k + 1) ≤ t₀) (hun : ∀ sv : ℝ, Crossed T' k sv → t₀ < T'.pl.ofSlow k sv)
    (hlt : overTilt pd.psi0 (flatControl (slowOf pd (t₀ + δ')))
      (pd.psi0 * Cof (frameOf T b k pn Γ.box.Tera) 1 (f (t₀ + δ'))) < 1) :
    ∃ T'' : Tower.TowerData g κc Pr,
      T.IsPartialRun (Tower.PDEIface.ofPDE g κc Pr Kop hK χ₀ hχ ηc b) Kop
      T'' k c pn.β pn.Λ pn.aPrev (t₀ + δ') ∧ T''.BaseOKRing Cg b ∧ RunsAgreeUpTo T'' T' k t₀ ∧
      RingRepack (frameOf T b k pn Γ.box.Tera) T' T'' f
        (rateOf (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
          (lawU (frameOf T b k pn Γ.box.Tera) pd Γ.RJ) t₀ (rateHist T') f)
        t₀ (t₀ + δ') ∧
      (δ' = η ∨ SwitchAt T'' k c (t₀ + δ')) ∧
      (T'.RunRegular k t₀ → PathClass (frameOf T b k pn Γ.box.Tera) ⊤ f (t₀ + δ') →
        ContDiffOn ℝ ∞ (rateOf (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
          (lawU (frameOf T b k pn Γ.box.Tera) pd Γ.RJ) t₀ (rateHist T') f) (Icc 0 (t₀ + δ')) →
        T''.RunRegular k (t₀ + δ')) ∧
      (∀ j, k + 2 ≤ j → ∀ t, T.pl.t k < t → t ≤ t₀ + δ' → T''.node j t = T''.xc t) ∧
      (t₀ + δ' < T''.pl.manStart (k + 1) → t₀ + δ' + 1 ≤ T''.pl.manStart (k + 1)) ∧
      (∀ m, m ≤ k + 1 → ∀ t ∈ Icc 0 (t₀ + δ'), Tower.TowerData.cwt T'' m t =
        Tower.TowerData.cwt T' m t) ∧
      t₀ + δ' ≤ T''.pl.t (k + 1) ∧ T''.pl.P = T'.pl.P := by
  classical
  obtain ⟨hagr, hβ', hst', -, hmsgt', -, hΛ', haP', h6', h7', h8', h9', -,
      -, -, h13', -, -, -, -⟩ := id hrun
  have hτ : t₀ < t₀ + δ' := by linarith
  have hδr : t₀ + δ' ≤ Γ.box.Tera := by linarith
  have hbox := hSF.boxOK
  have hpdψ : pd.psi0 = T'.pl.psi0 (k + 1) := hcons.psi0 hB
  have hpdϖ : pd.varpi = T'.pl.varpiS k := hcons.varpi hB
  have hpdms : pd.manStart = T'.pl.manStart (k + 1) := hcons.man_begun hB
  have hpdD : pd.D = c.D := hcons.D
  have htc : t₀ + δ' ≤ pd.tCross := by have := hcons.uncrossed hun; linarith
  have hϖ : 0 < T'.pl.varpiS k := by rw [← hpdϖ]; exact hbox.varpi.trans_le hpd.varpi.1
  have hψ₀ : 0 < T'.pl.psi0 (k + 1) := by rw [← hpdψ]; exact hbox.psi.trans_le hpd.psi.1
  have hψ₀1 : T'.pl.psi0 (k + 1) ≤ 1 := by rw [← hpdψ]; exact hpd.psi.2.trans hbox.psiHi
  have hψ₀pi : T'.pl.psi0 (k + 1) < Real.pi / 2 := by linarith [Real.pi_gt_three]
  have hslow_pd : ∀ t, slowOf pd t = T'.pl.slow k t := fun t ↦ by
    change pd.varpi * (t - pd.manStart) = T'.pl.varpiS k * (t - T'.pl.manStart (k + 1))
    rw [hpdϖ, hpdms]
  have hsv_slow : ∀ t, t ≤ t₀ + δ' → slowOf pd t ≤ svOf pd := fun t ht ↦ by
    unfold Evolution.Tower.slowOf Evolution.Tower.svOf
    rw [hpdϖ]
    exact mul_le_mul_of_nonneg_left (by linarith) hϖ.le
  have htk0 : 0 ≤ T.pl.t k := hSF.tk_nonneg
  have hist : ∀ s ∈ Icc 0 t₀, f s = (historyOf T T' b k pn Γ.box.Tera) s := hadm.hist
  have hCof1 : ∀ (ψ₀ : ℝ) (z : E (frameOf T b k pn Γ.box.Tera)),
      Cof (frameOf T b k pn Γ.box.Tera) ψ₀ z = ψ₀ * Cof (frameOf T b k pn Γ.box.Tera) 1 z :=
    fun ψ₀ z ↦ by unfold Cof; ring
  have htkk : T.pl.tIn (k + 1) = T.pl.t k := by
    change T.pl.t (k + 1 - 1) = T.pl.t k; rw [Nat.add_sub_cancel]
  have hTk : T.pl.tIn k ≤ T.pl.t k := by
    have := hSF.frameOK.tIn_mono k (k + 1) (by omega)
    simp only [frameOf, min_eq_left (le_refl (k + 1)), min_eq_left (Nat.le_succ k)] at this
    rwa [htkk] at this
  have hCrun : ∀ t ∈ Icc (T.pl.t k) t₀, T'.pl.childC k t =
      T'.pl.psi0 (k + 1) * Cof (frameOf T b k pn Γ.box.Tera) 1 (f t) := by
    intro t ht
    have h :=
      (historyOf_reads T T' b k pn Γ.box.Tera t (by rw [htkk]; exact ht.1) (hTk.trans ht.1)).2.2.2
    rw [← hist t ⟨htk0.trans ht.1, ht.2⟩] at h
    rw [← h, hCof1]
  obtain ⟨T'', hP1, hPm, hPall, hbase'', ht'', htk1'', hms'', -, -, hagr'', hB'', hruns, hhist,
      hrep, hψle, hψf, hψC'', hψrate, -, hends,
    hgeom, hSold, hSnew, hkc, hreal, hsteer'', hnodeK, husesK, hregO, hfreeO,
      hcwtO⟩ := local_step_repack_core Cg Kop hK χ₀ hχ ηc T T' b hηb k pn c Γ t₀ δ' ht₀ hδ hδr
      hrun hB' hSF hms1 (lawU (frameOf T b k pn Γ.box.Tera) pd Γ.RJ) Lφ Mφ hφ hcompat
        f hadm hode hψC
      (fun t ht ↦ ⟨fun i ↦ ((hclamp t ht).1 i).2,
        lt_trans (by norm_num) (hSF.sigW_ok t₀ ⟨ht₀, le_rfl⟩ (f t) (hball t ht))⟩) hslice hfree
      (T'.pl.manStart (k + 1)) (fun _ ↦ rfl) hmsle (Or.inl ⟨rfl, hB⟩) hcwOK
  have hRJpos : 0 < Γ.RJ := by
    have h := (norm_nonneg _).trans ((hSF.gradJ (T.pl.t k) ⟨le_rfl, ht₀⟩ ⟨0, by omega⟩).2)
    linarith [hSF.ρ_pos]
  have hψ₀'' : T''.pl.psi0 (k + 1) = T'.pl.psi0 (k + 1) := by
    change (T''.pl.P (k + 1)).psi0 = (T'.pl.P (k + 1)).psi0; rw [hP1, hSF.pn_eq]
  have hmslt : T.pl.t k < T'.pl.manStart (k + 1) := hmsgt'
  have hrate : ∀ t ∈ Icc t₀ (t₀ + δ'),
      rateOf (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
      (lawU (frameOf T b k pn Γ.box.Tera) pd Γ.RJ) t₀ (rateHist T') f t =
      lawU (frameOf T b k pn Γ.box.Tera) pd Γ.RJ t (f t)
        (siteGrads (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ) f
          (rateOf (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
            (lawU (frameOf T b k pn Γ.box.Tera) pd Γ.RJ) t₀ (rateHist T') f) t)
        (nodeGrads (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ) f
          (rateOf (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
            (lawU (frameOf T b k pn Γ.box.Tera) pd Γ.RJ) t₀ (rateHist T') f) t) := by
    intro t ht
    have h1 : HasDerivWithinAt (fun r ↦ (f r).1)
        (rateMap (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
          (lawU (frameOf T b k pn Γ.box.Tera) pd Γ.RJ) f
          (rateOf (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
            (lawU (frameOf T b k pn Γ.box.Tera) pd Γ.RJ) t₀ (rateHist T') f) t) (Icc t₀
            (t₀ + δ')) t := by
      exact (ContinuousLinearMap.fst ℝ ℝ _).hasFDerivAt.comp_hasDerivWithinAt t (hode t ht)
    have h2 : HasDerivWithinAt (fun r ↦ (f r).1)
        (rateOf (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
          (lawU (frameOf T b k pn Γ.box.Tera) pd Γ.RJ) t₀ (rateHist T') f t) (Icc t₀ (t₀ + δ')) t :=
      ((hψrate t ht).hasDerivWithinAt).congr (fun r hr ↦
        (hψf r ⟨(hSF.tk_nonneg.trans ht₀).trans hr.1, hr.2⟩).symm)
        (hψf t ⟨(hSF.tk_nonneg.trans ht₀).trans ht.1, ht.2⟩).symm
    exact (uniqueDiffOn_Icc hτ t ht).eq_deriv _ h2 h1
  have hCagree : ∀ t ∈ Icc (T.pl.t k) t₀, T''.pl.childC k t = T'.pl.childC k t := fun t ht ↦ by
    rw [(hgeom t ⟨ht.1, ht.2.trans hτ.le⟩).2.2.2, hψ₀'', hCrun t ht]
  have hCnew : ∀ t ∈ Icc (T.pl.t k) (t₀ + δ'), T''.pl.childC k t =
      Cof (frameOf T b k pn Γ.box.Tera) (T'.pl.psi0 (k + 1)) (f t) := fun t ht ↦ by
    rw [(hgeom t ht).2.2.2, hψ₀'', hCof1 (T'.pl.psi0 (k + 1))]
  have hms0 : T'.pl.manStart (k + 1) ∈ Icc (T.pl.t k) t₀ := ⟨hmslt.le, hB⟩
  have hAgms : T''.pl.Agrad k (T'.pl.manStart (k + 1)) =
      T'.pl.Agrad k (T'.pl.manStart (k + 1)) := by
    rcases Nat.eq_zero_or_pos k with hk0 | hk
    · subst hk0
      have hψe : T''.pl.ψ (T'.pl.manStart (0 + 1)) = T'.pl.ψ (T'.pl.manStart (0 + 1)) := hψle _ hB
      simp [Tower.TowerData.Agrad, Tower.TowerData.Theta, Tower.TowerData.xi, Tower.TowerData.xiN,
          Tower.TowerData.N, hbase'', hψe]
    · obtain ⟨-, -, hkinAg, -⟩ := hruns.1
      have htInk : T''.pl.tIn k = T'.pl.tIn k := ht'' (k - 1) (Nat.sub_le k 1)
      have htInk' : T'.pl.tIn k ≤ T'.pl.manStart (k + 1) := by
        rw [show T'.pl.tIn k = T.pl.tIn k from (hagr.pl.times (k - 1) (by omega)).1]
        exact hTk.trans hmslt.le
      obtain ⟨hXe, hRe⟩ := hkinAg k hk (by omega) (T'.pl.manStart (k + 1)) ⟨htInk ▸ htInk', hB⟩
      have hX : T''.pl.X k (T'.pl.manStart (k + 1)) = T'.pl.X k (T'.pl.manStart (k + 1)) :=
        funext hXe
      have hR := (hRe (T''.pl.tIn k) ⟨le_rfl, htInk ▸ (htInk'.trans hB)⟩).2
      have hN1 : T''.pl.N (k - 1) = T'.pl.N (k - 1) := by
        unfold Tower.TowerData.N; rw [hbase'']
        by_cases h0 : k - 1 = 0
        · rw [ite_eq_left h0, ite_eq_left h0]
        · rw [ite_eq_right h0, ite_eq_right h0, hPm (k - 1) (by omega)]
      have hNk : T''.pl.N k = T'.pl.N k := by
        unfold Tower.TowerData.N; rw [ite_eq_right (by omega),
            ite_eq_right (by omega), hPm k le_rfl]
      have hrampk : T''.pl.ramp k (T'.pl.manStart (k + 1)) =
          T'.pl.ramp k (T'.pl.manStart (k + 1)) := by
        unfold Tower.TowerData.ramp; rw [hN1, htInk]
      have hgrk : T''.pl.growth k (T'.pl.manStart (k + 1)) =
          T'.pl.growth k (T'.pl.manStart (k + 1)) := by
        unfold Tower.TowerData.growth; rw [hR, htInk]
      have hTh : T''.pl.Theta k (T'.pl.manStart (k + 1)) =
          T'.pl.Theta k (T'.pl.manStart (k + 1)) := by
        unfold Tower.TowerData.Theta
        rw [ite_eq_right (by omega), ite_eq_right (by omega), hrampk, hgrk, hPm k le_rfl]
      have hxik : T''.pl.xi k (T'.pl.manStart (k + 1)) = T'.pl.xi k (T'.pl.manStart (k + 1)) := by
        unfold Tower.TowerData.xi Tower.TowerData.xiN
        rw [ite_eq_right (by omega), ite_eq_right (by omega), hX, hNk]
      unfold Tower.TowerData.Agrad; rw [hTh, hxik]
  have hϖ'' : T''.pl.varpiS k = T'.pl.varpiS k := by
    change T''.pl.psi0 (k + 1) * Real.sqrt (κc * T''.pl.Agrad k (T''.pl.manStart (k + 1))) =
        T'.pl.psi0 (k + 1) * Real.sqrt (κc * T'.pl.Agrad k (T'.pl.manStart (k + 1)))
    rw [hψ₀'', hms'', hAgms]
  have hslow'' : ∀ t, T''.pl.slow k t = T'.pl.slow k t := fun t ↦ by
    change T''.pl.varpiS k * (t - T''.pl.manStart (k + 1)) =
        T'.pl.varpiS k * (t - T'.pl.manStart (k + 1)); rw [hϖ'', hms'']
  have hofSlow'' : ∀ s, T''.pl.ofSlow k s = T'.pl.ofSlow k s := fun s ↦ by
    change T''.pl.manStart (k + 1) + s / T''.pl.varpiS k = T'.pl.manStart (k + 1) +
        s / T'.pl.varpiS k; rw [hϖ'', hms'']
  have hϖne : T'.pl.varpiS k ≠ 0 := hϖ.ne'
  have hslow_of : ∀ s, T'.pl.slow k (T'.pl.ofSlow k s) = s := fun s ↦ by
    change T'.pl.varpiS k * (T'.pl.manStart (k + 1) + s / T'.pl.varpiS k - T'.pl.manStart (k + 1)) =
        s; field_simp; ring
  have hof_slow : ∀ t, T'.pl.ofSlow k (T'.pl.slow k t) = t := fun t ↦ by
    change T'.pl.manStart (k + 1) + T'.pl.varpiS k * (t - T'.pl.manStart (k + 1)) / T'.pl.varpiS k =
        t; field_simp; ring
  have hof_mono : ∀ {a b : ℝ}, a ≤ b → T'.pl.ofSlow k a ≤ T'.pl.ofSlow k b := fun {a b} h ↦ by
    change T'.pl.manStart (k + 1) + a / T'.pl.varpiS k ≤ T'.pl.manStart (k + 1) + b / T'.pl.varpiS k
    gcongr
  have hof_lt : ∀ {a b : ℝ}, a < b → T'.pl.ofSlow k a < T'.pl.ofSlow k b := fun {a b} h ↦ by
    change T'.pl.manStart (k + 1) + a / T'.pl.varpiS k < T'.pl.manStart (k + 1) + b / T'.pl.varpiS k
    gcongr
  have hslow_nn : ∀ t, T'.pl.manStart (k + 1) ≤ t → 0 ≤ T'.pl.slow k t := fun t ht ↦
    show 0 ≤ T'.pl.varpiS k * (t - T'.pl.manStart (k + 1)) from mul_nonneg hϖ.le (by linarith)
  obtain ⟨ψref', pe', C', SD', href0', hrefD',
      ⟨sv', σv', hsv'0, hβ'lt, hβ'eq, hβ'der, hpe', hSD'⟩, hrel'⟩ :=
    h13' hB
  set s₁ : ℝ := T'.pl.slow k t₀ with hs₁
  set s₀ : ℝ := T'.pl.slow k (t₀ + δ') with hs₀
  have hs₁0 : 0 ≤ s₁ := hslow_nn t₀ hB
  have hs₁s₀ : s₁ < s₀ := by
    rw [hs₁, hs₀]
    change T'.pl.varpiS k * (t₀ - T'.pl.manStart (k + 1)) < T'.pl.varpiS k * (t₀ + δ' -
      T'.pl.manStart (k + 1)); gcongr
  have hofs₁ : T'.pl.ofSlow k s₁ = t₀ := hof_slow t₀
  have hofs₀ : T'.pl.ofSlow k s₀ = t₀ + δ' := hof_slow (t₀ + δ')
  have hC'run : ∀ s ∈ Icc 0 s₁, C' s = T'.pl.childC k (T'.pl.ofSlow k s) := fun s hs ↦ by
    have h :=
      (hrel' (T'.pl.ofSlow k s) ⟨show T'.pl.manStart (k + 1) ≤ T'.pl.manStart (k + 1) +
          s / T'.pl.varpiS k by
        linarith [div_nonneg hs.1 hϖ.le],
      hofs₁ ▸ hof_mono hs.2⟩).1
    rwa [hslow_of] at h
  have hsv'gt : s₁ < sv' := by
    by_contra hle; push Not at hle
    have hcr : Crossed T' k sv' := by
      refine ⟨hsv'0, fun s hs ↦ ?_, ?_⟩
      · rw [← hC'run s ⟨hs.1, hs.2.le.trans hle⟩]; exact hβ'lt s hs
      · rw [← hC'run sv' ⟨hsv'0.le, hle⟩]; exact hβ'eq
    have := hun sv' hcr
    rw [← hofs₁] at this
    exact absurd (hof_mono hle) (not_le.2 this)
  set ψ₀ : ℝ := T'.pl.psi0 (k + 1) with hψ₀def
  have htan : 0 < Real.tan ψ₀ := Real.tan_pos_of_pos_of_lt_pi_div_two hψ₀ hψ₀pi
  set s₂ : ℝ := max s₀ 1 + 1 with hs₂
  have hs₂1 : 1 < s₂ := by rw [hs₂]; linarith [le_max_right s₀ 1]
  have hs₀s₂ : s₀ < s₂ := by rw [hs₂]; linarith [le_max_left s₀ 1]
  set CN : ℝ → ℝ := fun s ↦
      if s ≤ s₁ then C' s else if s ≤ s₀ then Cof (frameOf T b k pn Γ.box.Tera) ψ₀ (f
        (T'.pl.ofSlow k s))
    else if s ≤ s₂ then 0 else (s - s₂) * (ψ₀ / Real.tan ψ₀) with hCN
  set peN : ℝ → ℝ := fun s ↦ ψ₀ * flatRealizedControl ψ₀ 1 c.D (s₂ + 1) CN s with hpeN
  set ψrefN : ℝ → ℝ := fun t ↦ T''.pl.ψ t - ψ₀ * flatStep (T''.pl.slow k t) with hψrefN
  have hCN1 : ∀ s, s ≤ s₁ → CN s = C' s := fun s hs ↦ ite_eq_left hs
  have hCN2 : ∀ s, s₁ < s → s ≤ s₀ →
      CN s = Cof (frameOf T b k pn Γ.box.Tera) ψ₀ (f (T'.pl.ofSlow k s)) := fun s h1 h2 ↦ by
    change (if s ≤ s₁ then _ else if s ≤ s₀ then _ else _) = _
    rw [ite_eq_right (not_le.2 h1), ite_eq_left h2]
  have hCN3 : ∀ s, s₀ < s → s ≤ s₂ → CN s = 0 := fun s h1 h2 ↦ by
    change (if s ≤ s₁ then _ else if s ≤ s₀ then _ else if s ≤ s₂ then (0 : ℝ) else _) = _
    rw [ite_eq_right (not_le.2 (hs₁s₀.trans h1)), ite_eq_right (not_le.2 h1), ite_eq_left h2]
  have hCN4 : ∀ s, s₂ < s → CN s = (s - s₂) * (ψ₀ / Real.tan ψ₀) := fun s h1 ↦ by
    change (if s ≤ s₁ then _ else if s ≤ s₀ then _ else if s ≤ s₂ then (0 : ℝ) else _) = _
    rw [ite_eq_right (not_le.2 (hs₁s₀.trans (hs₀s₂.trans h1))),
        ite_eq_right (not_le.2 (hs₀s₂.trans h1)), ite_eq_right (not_le.2 h1)]
  have hCNrun : ∀ t ∈ Icc (T'.pl.manStart (k + 1)) (t₀ + δ'), CN (T'.pl.slow k t) =
      T''.pl.childC k t := by
    intro t ht
    by_cases hle : t ≤ t₀
    · have hs : T'.pl.slow k t ≤ s₁ := by
        rw [hs₁]; change T'.pl.varpiS k * (t - _) ≤ T'.pl.varpiS k * (t₀ - _); gcongr
      rw [hCN1 _ hs, hC'run _ ⟨hslow_nn t ht.1, hs⟩, hof_slow, hCagree t ⟨hmslt.le.trans ht.1, hle⟩]
    · push Not at hle
      have hs1 : s₁ < T'.pl.slow k t := by
        rw [hs₁]; change T'.pl.varpiS k * (t₀ - _) < T'.pl.varpiS k * (t - _); gcongr
      have hs0 : T'.pl.slow k t ≤ s₀ := by
        rw [hs₀]
        change T'.pl.varpiS k * (t - _) ≤ T'.pl.varpiS k * (t₀ + δ' - _)
        gcongr
        exact ht.2
      rw [hCN2 _ hs1 hs0, hof_slow, hCnew t ⟨hmslt.le.trans ht.1, ht.2⟩]
  have hcoast : ∀ s, s₂ < s → overTilt ψ₀ (flatControl s) (CN s) = s - s₂ := by
    intro s hs
    rw [hCN4 s hs]
    simp only [overTilt, flatControl, flatStep_of_one_le s (by linarith), mul_one]
    field_simp
  have hβlt : ∀ s ∈ Ico 0 (s₂ + 1), overTilt ψ₀ (flatControl s) (CN s) < 1 := by
    intro s hs
    rcases le_or_gt s s₁ with h1 | h1
    · rw [hCN1 s h1]; exact hβ'lt s ⟨hs.1, lt_of_le_of_lt h1 hsv'gt⟩
    rcases le_or_gt s s₀ with h2 | h2
    · rw [hCN2 s h1 h2]
      have ht : T'.pl.ofSlow k s ∈ Ioc t₀ (t₀ + δ') := ⟨hofs₁ ▸ hof_lt h1, hofs₀ ▸ hof_mono h2⟩
      rcases lt_or_eq_of_le ht.2 with hlt' | heq
      · have h := hnocross (by rw [hpdms]; exact hB) (by linarith) (T'.pl.ofSlow k s)
            ⟨ht.1.le, hlt'⟩
        rwa [hslow_pd, hslow_of, hpdψ, ← hCof1] at h
      · have hs' : s = s₀ := by rw [← hslow_of s, heq]
        have h := hlt
        rw [hslow_pd, hpdψ, ← hCof1] at h
        rw [heq, hs']; exact h
    rcases le_or_gt s s₂ with h3 | h3
    · rw [hCN3 s h2 h3]; simp [overTilt]
    · rw [hcoast s h3]; linarith [hs.2]
  have hExc : Tower.flatScheme.IsExcursion ψ₀ c.D peN CN (s₂ + 1 + c.D) := by
    refine ⟨s₂ + 1, 1, by linarith, hβlt, by rw [hcoast _ (by linarith)]; ring,
        ?_, fun s _ ↦ rfl, rfl⟩
    have hev : (fun s ↦ overTilt ψ₀ (flatControl s) (CN s)) =ᶠ[𝓝 (s₂ + 1)] fun s ↦ s - s₂ :=
      Filter.eventually_of_mem (Ioi_mem_nhds (by linarith : s₂ < s₂ + 1)) fun s hs ↦ hcoast s hs
    exact (((hasDerivAt_id (s₂ + 1)).sub_const s₂).congr_of_eventuallyEq hev).hasDerivWithinAt
  have hpeN0 : ∀ s, s ≤ s₀ → peN s = ψ₀ * flatStep s := fun s hs ↦ by
    change ψ₀ * flatRealizedControl ψ₀ 1 c.D (s₂ + 1) CN s = _
    unfold flatRealizedControl flatControl; rw [ite_eq_left (by linarith)]
  have hpe'0 : ∀ s ∈ Icc 0 s₁, pe' s = ψ₀ * flatStep s := fun s hs ↦ by
    rw [hpe' s hs.1]; unfold flatRealizedControl flatControl; rw [ite_eq_left (by linarith [hs.2])]
  have hrefOld : ∀ t ∈ Icc (T'.pl.manStart (k + 1)) t₀, ψrefN t = ψref' t := by
    intro t ht
    have hs : T'.pl.slow k t ∈ Icc 0 s₁ := ⟨hslow_nn t ht.1, by
      rw [hs₁]; change T'.pl.varpiS k * (t - _) ≤ T'.pl.varpiS k * (t₀ - _); gcongr; exact ht.2⟩
    have h := (hrel' t ht).2
    change T''.pl.ψ t - ψ₀ * flatStep (T''.pl.slow k t) = ψref' t
    rw [hψle t ht.2, hslow'', h, hpe'0 _ hs]; ring
  have hpdCf : 0 < pd.Cfloor := by rw [hpd.Cfloor]; exact hbox.C
  have hpdCC : pd.Cfloor ≤ pd.Chi := by rw [hpd.Cfloor, hpd.Chi]; exact hbox.CC
  have hpdDne : pd.D ≠ 0 := by rw [hpdD]; exact c.pos.ne'
  have hdN : ∀ t' ∈ Icc t₀ (t₀ + δ'), HasDerivAt ψrefN (-(T''.StrueR k t')) t' := by
    intro t' ht'
    have hsl : HasDerivAt (fun t ↦ T''.pl.slow k t) (T'.pl.varpiS k) t' := by
      have : (fun t ↦ T''.pl.slow k t) = fun t ↦ T'.pl.varpiS k * (t - T'.pl.manStart (k + 1)) :=
        funext fun t ↦ hslow'' t
      rw [this]
      simpa using ((hasDerivAt_id t').sub_const (T'.pl.manStart (k + 1))).const_mul (T'.pl.varpiS k)
    have hH : HasDerivAt (fun t ↦ ψ₀ * flatStep (T''.pl.slow k t))
        (ψ₀ * (deriv flatStep (T''.pl.slow k t') * T'.pl.varpiS k)) t' :=
      (((flatStep_contDiff.differentiable (by simp)).differentiableAt.hasDerivAt).comp t'
        hsl).const_mul ψ₀
    have hval : rateOf (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
        (lawU (frameOf T b k pn Γ.box.Tera) pd Γ.RJ) t₀ (rateHist T') f t' =
        -(T''.StrueR k t') + ψ₀ * (deriv flatStep (T''.pl.slow k t') * T'.pl.varpiS k) := by
      have hσ := hSF.sigW_ok t₀ ⟨ht₀, le_rfl⟩ (f t') (hball t' ht')
      have hn := local_step_repack_window_aux_n_ne _ _ hσ
      have hD := fun i ↦ ((hclamp t' ht').1 i).2
      have hL := hrate t' ht'
      rw [lawU_pre_value (frameOf T b k pn Γ.box.Tera) pd Γ.RJ (hpdψ ▸ hψ₀) (hpdψ ▸ hψ₀pi) hsv
          hpdDne hpdCf hpdCC t' (hsv_slow t' ht'.2)] at hL
      unfold aW denClamp at hL
      rw [local_step_repack_window_aux_clampOp hRJpos
          (local_step_repack_window_aux_Dhat0 _ hRJpos _ hD),
        max_eq_left (by linarith)] at hL
      have hL' := (eq_div_iff (by linarith : sigW (frameOf T b k pn Γ.box.Tera) (f t') ≠ 0)).1 hL
      have hsol := local_step_repack_window_aux_solve (frameOf T b k pn Γ.box.Tera) (f t') _ hn
          hL' (hSnew t' ht')
      rw [hslow_pd, hpdψ, hpdϖ] at hsol
      rw [hslow'']
      linear_combination hsol
    have h := (hψrate t' ht').sub hH
    rw [hval, add_sub_cancel_right] at h
    exact h
  have hdNall : ∀ t' ∈ Icc (T'.pl.manStart (k + 1)) (t₀ + δ'),
      HasDerivWithinAt ψrefN (-(T''.StrueR k t')) (Icc (T'.pl.manStart (k + 1)) (t₀ + δ')) t' := by
    intro t' ht'
    by_cases hlt : t' < t₀
    · have h := hrefD' t' ⟨ht'.1, hlt.le⟩
      have h1 : HasDerivWithinAt ψref' (-(T'.StrueR k t'))
          (Icc (T'.pl.manStart (k + 1)) (t₀ + δ')) t' :=
        h.mono_of_mem_nhdsWithin (mem_nhdsWithin_iff_exists_mem_nhds_inter.2
          ⟨Iio t₀, Iio_mem_nhds hlt, fun y hy ↦ ⟨hy.2.1, le_of_lt hy.1⟩⟩)
      have hev : ψrefN =ᶠ[𝓝[Icc (T'.pl.manStart (k + 1)) (t₀ + δ')] t'] ψref' :=
        Filter.eventually_of_mem (inter_mem_nhdsWithin _ (Iio_mem_nhds hlt)) fun y hy ↦
          hrefOld y ⟨hy.1.1, le_of_lt hy.2⟩
      rw [hSold t' ⟨hmslt.le.trans ht'.1, hlt.le⟩]
      exact h1.congr_of_eventuallyEq hev (hrefOld t' ⟨ht'.1, hlt.le⟩)
    · push Not at hlt
      exact (hdN t' ⟨hlt, ht'.2⟩).hasDerivWithinAt
  refine ⟨T'', ⟨hagr'', by rw [hP1], by rw [hP1, ← hSF.pn_eq]; exact hst', by linarith, ?_, fun h ↦
      absurd h (not_lt.2 htk1''),
    by rw [hP1], by rw [hP1],
    ?_, ?_, ?_, ?_, hψC'', ⟨hends.2.1, hends.1, hends.2.2⟩, hkc, ?_, hsteer'', hreal, hnodeK,
      husesK⟩, hB'', hruns, hrep, ?_, hregO, hfreeO,
    fun h ↦ absurd h (by rw [hms'']; linarith), hcwtO, htk1'', hPall⟩
  · rw [hms'']; exact hmslt
  · rw [hCagree _ ⟨le_rfl, ht₀⟩, hψ₀'']; exact h6'
  · intro hk' t' ht' hlt
    rw [hms''] at hlt
    have hle : t' ≤ t₀ := hlt.le.trans hB
    rw [hCagree t' ⟨ht'.1, hle⟩, hψ₀'']; exact h7' hk' t' ⟨ht'.1, hle⟩ hlt
  · intro _; rw [hms'', hCagree _ hms0, hψ₀'']; exact h8' hB
  · intro t' ht'
    have hmin : min (t₀ + δ') (T''.pl.manStart (k + 1)) = T'.pl.manStart (k + 1) := by cas
    rw [hmin] at ht' ⊢
    have hmin' : min t₀ (T'.pl.manStart (k + 1)) = T'.pl.manStart (k + 1) := min_eq_right hB
    have h := h9' t' (by rw [hmin']; exact ht')
    rw [hmin'] at h
    rw [hSold t' ⟨ht'.1, ht'.2.trans hB⟩]
    exact h.congr (fun y hy ↦ hψle y (hy.2.trans hB)) (hψle t' (ht'.2.trans hB))
  · intro _
    refine ⟨ψrefN, peN, CN, s₂ + 1 + c.D, ?_, ?_, by rw [hψ₀'']; exact hExc, fun t' ht' ↦ ?_⟩
    · rw [hms'']
      change T''.pl.ψ (T'.pl.manStart (k + 1)) -
          ψ₀ * flatStep (T''.pl.slow k (T'.pl.manStart (k + 1))) = T''.pl.ψ (T'.pl.manStart (k + 1))
      rw [hslow'', show T'.pl.slow k (T'.pl.manStart (k + 1)) = 0 from by
        change T'.pl.varpiS k * (T'.pl.manStart (k + 1) - T'.pl.manStart (k + 1)) = 0
        simp, flatStep_of_nonpos 0 le_rfl]
      ring
    · rw [hms'']; exact hdNall
    · rw [hms''] at ht'
      refine ⟨by rw [hslow'']; exact hCNrun t' ht', ?_⟩
      have hs0 : T'.pl.slow k t' ≤ s₀ := by
        rw [hs₀]
        change T'.pl.varpiS k * (t' - _) ≤ T'.pl.varpiS k * (t₀ + δ' - _)
        gcongr
        exact ht'.2
      change T''.pl.ψ t' = (T''.pl.ψ t' - ψ₀ * flatStep (T''.pl.slow k t')) + peN (T''.pl.slow k t')
      rw [hslow'', hpeN0 _ hs0]; ring
  · rcases hend with h | ⟨h, -⟩ | ⟨-, -, h⟩ | ⟨h, -⟩
    · exact Or.inl h
    · rw [hpdms] at h; exact absurd hB (not_le.2 h)
    · rw [h] at hlt; exact absurd hlt (lt_irrefl _)
    · exact absurd (h.trans_lt hτ) (not_lt.2 htc)

end Evolution
end Ring
end EulerBlowup
