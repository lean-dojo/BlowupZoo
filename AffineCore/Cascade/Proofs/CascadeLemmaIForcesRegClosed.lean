/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Cascade.Construction.Prop57iSupportAux

public import AffineCore.Cascade.Statement.Main
import AffineCore.Cascade.Construction.CascadeIForcesAux
import AffineCore.Cascade.Construction.CascadeIForcesRegAux
import AffineCore.Cascade.Construction.HypFacets
import AffineCore.Cascade.Construction.LevelSettingFacets
import AffineCore.Cascade.Framework.Periodic
import AffineCore.Cascade.Proofs.HattedFrameAtExistsClosed

/-!
# Cascade lemma (i): smoothness of the forces

The three forces of a layer are smooth on `[0, T*) × ℝ²` and vanish up to the planting time
(`cascadeLemma_i_forces_reg_closed.proof`).
-/

public section

noncomputable section
open Real Set
open scoped ContDiff Topology

namespace AffineCore.Cascade

open BoussinesqBlowup CascadeClasses TwoScale
open AffineCore.Construction.Cascade
open AffineCore.Construction.Cascade.CascadeIForcesAux

/-- Lemma 5.3 (i), regularity of the forces, by the hatted frames
(`HattedFrameAtExistsClosed.proof`). Under the cascade hypotheses, `layerFTheta`, `layerE` and each
component of `layerFu` are smooth on the slab and zero for `t ≤ t_in(m)`. -/
theorem cascadeLemma_i_forces_reg_closed.proof : cascadeLemma_i_forces_reg_closed := by
  intro W Lc A Cb P B ε Cprime cj CRc
  refine ⟨⟨fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 0⟩,
    ⟨fun _ ↦ le_rfl, fun _ ↦ le_rfl, fun _ ↦ le_rfl, fun _ ↦ le_rfl⟩,
    fun _ ↦ 0, fun _ ↦ le_rfl, 0, ?_⟩
  intro N1 k S _ _ _ _ m _ K Θb Ψb L Minv ah bh Sc Y hyp
  obtain ⟨hcasc, -, hLS, -, -, hset⟩ := hyp
  have hbase := hcasc.base
  obtain ⟨Mh, Mhinv, hMh, hMhinv, -, hagree⟩ :=
    HattedFrameAtExistsClosed.proof W Lc P B ε N1 k S m Cb Cprime cj CRc K _ hbase
  obtain ⟨⟨ht0, htin, hT, hell, -, -⟩, -, -, -, -⟩ := hLS
  have hdata := hset.data
  have hfam := hset.family
  have heqs := hfam.eqs
  set D := Sc.toFrame
  set J := J k m
  have hcdom : D.cdom = Ioo 0 S.Tstar := by
    change Ioo D.t0 D.Tstar = Ioo 0 S.Tstar; rw [ht0, hT]
  have hV : ∀ n ≤ J, ContDiffOn ℝ ∞ (lvV Y n) D.slab := fun n hn ↦ hfam.smoothV hn
  have hΨ : ∀ n ≤ J, ContDiffOn ℝ ∞ (PsiLv L Y n) D.slab := fun n hn ↦ by
    change ContDiffOn ℝ ∞ (fun y ↦ (L.N * L.sigma)⁻¹ * (L.kinv y.1 * sAnti (lvW Y n) y)) D.slab
    have hk : ContDiffOn ℝ ∞ (fun y : P3 ↦ L.kinv y.1) D.slab :=
      hdata.kinv_smooth.comp contDiff_fst.contDiffOn (fun y hy ↦ hy)
    have hsA : ContDiffOn ℝ ∞ (sAnti (lvW Y n)) D.slab :=
      CascadeClasses.contDiffOn_sAnti D.isOpen_slab D.sCyl_slab (hfam.smoothW hn)
    exact contDiffOn_const.mul (hk.mul hsA)
  have h0 : CascadeClasses.Early D.tin (lvV Y 0) ∧ CascadeClasses.Early D.tin (lvW Y 0) := by
    constructor
    · rw [heqs.level0V]; exact earlyT_prod (fun t ht ↦ (hdata.products_zero t ht).1) P.F _
    · rw [heqs.level0W]; exact earlyT_prod (fun t ht ↦ (hdata.products_zero t ht).2) P.F _
  have hlv := earlyT_lv_levels (L := L) h0 heqs.solves
  have heV : CascadeClasses.Early D.tin (Fields.sumUpTo J (lvV Y)) :=
    earlyT_sumUpTo fun n hn ↦ (hlv n hn).1
  have heΨ : CascadeClasses.Early D.tin (Fields.sumUpTo J (PsiLv L Y)) :=
    earlyT_sumUpTo fun n hn ↦ LayerResidualEarly.early_psiL L (hlv n hn).2
  have hMh' : ContDiffOn ℝ ∞ Mh D.cdom := by rw [hcdom]; exact hMh
  have hMhinv' : ContDiffOn ℝ ∞ Mhinv D.cdom := by rw [hcdom]; exact hMhinv
  have hG' : ContDiffOn ℝ ∞ (S.Gbelow P N1 k m) D.cdom := by
    rw [hcdom]; exact hbase.gbelow_smooth_open
  have hζh : ContDiffOn ℝ ∞ (fun t ↦ covec (Mhinv t) (S.p m)) (Ioo D.t0 D.Tstar) :=
    CascadeIForcesRegAux.cd_covecVec hMhinv' _
  have hagreeI : ∀ t ∈ Ico D.tin D.Tstar, S.Minv m t = Mhinv t ∧ S.M m t = Mh t ∧
      S.zeta m t = covec (Mhinv t) (S.p m) := by
    intro t ht
    have ht' : t ∈ S.Iwin m := by rw [htin, hT] at ht; exact ht
    obtain ⟨h1, h2⟩ := hagree t ht'
    exact ⟨h2.symm, h1.symm, by rw [hbase.zeta_eq ht', h2]⟩
  have hΦθ := CascadeIForcesRegAux.cd_Etheta D (N P N1 m) hMh' hMhinv' (S.p m) hG' hV hΨ
  have hΦω := CascadeIForcesRegAux.cd_Eomega D (N P N1 m) hMhinv' (S.p m) hV hΨ
  have hθnat := contDiffOn_natural_of_early D.t0_lt_tin hΦθ
    (earlyT_Etheta heV heΨ _ _ _ _ _) (N := N P N1 m) hζh hMhinv'
  have hωnat := contDiffOn_natural_of_early D.t0_lt_tin hΦω
    (LayerResidualEarly.Eomega_early heV heΨ _ _ _) (N := N P N1 m) hζh hMhinv'
  have hθeq : ∀ t, t < S.Tstar → ∀ x, layerFTheta P N1 k S m L Y t x
      = CascadeClasses.natural (N P N1 m) (fun τ ↦ covec (Mhinv τ) (S.p m)) Mhinv
          (Planar.Etheta (N P N1 m) Mh Mhinv (S.p m) (S.Gbelow P N1 k m)
            (Fields.sumUpTo J (lvV Y)) (Fields.sumUpTo J (PsiLv L Y))) (t, x) := by
    intro t ht x
    have ht' : t < D.Tstar := by rw [hT]; exact ht
    exact natural_congr_of_early (earlyT_Etheta heV heΨ _ _ _ _ _) (earlyT_Etheta heV heΨ _ _ _ _ _)
      (fun τ hτ ↦ (hagreeI τ hτ).2.2) (fun τ hτ ↦ (hagreeI τ hτ).1)
      (fun z _ hz2 ↦ Etheta_congr_of_early heV heΨ _ (fun τ hτ ↦ (hagreeI τ hτ).2.1)
        (fun τ hτ ↦ (hagreeI τ hτ).1) _ _ z hz2) ht' x
  have hωeq : ∀ t, t < S.Tstar → ∀ x, layerE P N1 k S m L Y t x
      = CascadeClasses.natural (N P N1 m) (fun τ ↦ covec (Mhinv τ) (S.p m)) Mhinv
          (Planar.Eomega (N P N1 m) Mhinv (S.p m)
            (Fields.sumUpTo J (lvV Y)) (Fields.sumUpTo J (PsiLv L Y))) (t, x) := by
    intro t ht x
    have ht' : t < D.Tstar := by rw [hT]; exact ht
    exact natural_congr_of_early (LayerResidualEarly.Eomega_early heV heΨ _ _ _)
        (LayerResidualEarly.Eomega_early heV heΨ _ _ _)
      (fun τ hτ ↦ (hagreeI τ hτ).2.2) (fun τ hτ ↦ (hagreeI τ hτ).1)
      (fun z _ hz2 ↦ Eomega_congr_of_early heV heΨ _ (fun τ hτ ↦ (hagreeI τ hτ).1) _ z hz2) ht' x
  have hTeq : D.Tstar = S.Tstar := hT
  have hθcd : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ layerFTheta P N1 k S m L Y z.1 z.2)
      (Ico 0 S.Tstar ×ˢ univ) :=
    contDiffOn_Ico_of_congr (by rw [← hTeq]; exact hθnat) hθeq
  have hωcd : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ layerE P N1 k S m L Y z.1 z.2)
      (Ico 0 S.Tstar ×ˢ univ) :=
    contDiffOn_Ico_of_congr (by rw [← hTeq]; exact hωnat) hωeq
  have hplant : ∀ t : ℝ, t ≤ S.tIn m → ∀ x : R2, layerFTheta P N1 k S m L Y t x = 0 ∧
      layerE P N1 k S m L Y t x = 0 ∧ layerFu P N1 k S m L Y t x = 0 := by
    intro t ht x
    have ht' : t ≤ D.tin := by rw [htin]; exact ht
    have h1 := natural_eq_zero_of_earlyT (earlyT_Etheta heV heΨ (N P N1 m) (S.M m) (S.Minv m)
      (S.p m) (S.Gbelow P N1 k m)) (N P N1 m) (S.zeta m) (S.Minv m) ht' x
    have h2 : ∀ y, layerE P N1 k S m L Y t y = 0 := fun y ↦
      natural_eq_zero_of_earlyT
        (LayerResidualEarly.Eomega_early heV heΨ (N P N1 m) (S.Minv m) (S.p m))
        (N P N1 m) (S.zeta m) (S.Minv m) ht' y
    refine ⟨h1, h2 x, ?_⟩
    change Planar.Rc P.phi0 (layerE P N1 k S m L Y t) x = 0
    rw [show layerE P N1 k S m L Y t = fun _ ↦ 0 from funext h2, Planar.Rc_zero]
  have hoff := offA_lv_levels (L := L) hdata.ah_smooth hdata.bh_smooth
    ⟨by
      rw [heqs.level0V]
      exact offA_lv_prod_off D hdata.f_zero (fun t ↦ S.ramp P N1 k m t * S.Theta m t) P.F,
     by
      rw [heqs.level0W]
      exact offA_lv_prod_off D hdata.f_zero (fun t ↦ S.ramp P N1 k m t * S.OmegaHat P N1 m t)
        P.F⟩ heqs.solves
  have hoffΦ := offA_Eomega (offA_sumUpTo fun n hn ↦ (hoff n hn).1)
    (offA_sumUpTo fun n hn ↦ SourcesOffTube.OffTube.Psi L (hoff n hn).2) (N P N1 m)
      (S.Minv m) (S.p m)
  have hsuppE : ∀ t ∈ Ico 0 S.Tstar, ∀ x : R2, 1 / 4 < ‖x‖ → layerE P N1 k S m L Y t x = 0 := by
    intro t ht x hx
    rcases lt_or_ge t (S.tIn m) with hlt | hge
    · exact (hplant t hlt.le x).2.1
    · have htube : tube (S.Minv m t) (ell P N1 m) ⊆ Metric.closedBall (0 : R2) (1 / 4) :=
        (hcasc.h6.1 t ⟨hge, ht.2⟩).2.2.2.2.2.2.1
      have hxt : x ∉ tube (S.Minv m t) (ell P N1 m) := fun hxt ↦
        not_le.2 hx (by simpa using htube hxt)
      rw [← hell] at hxt
      exact natural_eq_zero_off_tube hoffΦ _ _ _ t hxt
  have hfu : ∀ j : Fin 2, ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ layerFu P N1 k S m L Y z.1 z.2 j)
      (Ico 0 S.Tstar ×ˢ univ) := by
    intro j
    rw [contDiffOn_infty]
    intro kk
    exact ((hbase.h7 kk).2 (layerE P N1 k S m L Y) (hωcd.of_le (by exact_mod_cast le_top))
      hsuppE).1 j
  exact ⟨hθcd, hωcd, hfu, hplant⟩

end AffineCore.Cascade
