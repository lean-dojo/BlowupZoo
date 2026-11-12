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

/-!
# Regularity and support of the vorticity residual for part (iii)

The velocity force of a layer is `Rc phi0` of its vorticity residual `layerE`, and the bound on `Rc`
in `H7` asks that the residual be `C^k` on `[0, T*) × ℝ²` for every `k` and vanish outside the ball
of radius `1/4`. `casc_iii_ereg` proves both under the cascade lemma hypotheses.
-/

public section

noncomputable section
open Real Set
open scoped ContDiff Topology

namespace AffineCore.Construction.Cascade.CascIIIERegAux

open BoussinesqBlowup AffineCore AffineCore.Cascade AffineCore.CascadeClasses AffineCore.TwoScale
open AffineCore.Construction.Cascade
open AffineCore.Construction.Cascade.CascadeIForcesAux

/-- Under the cascade lemma hypotheses, with hatted flow maps that agree with the readout on the
window, the vorticity residual of the layer is `C^k` on `[0, T*) × ℝ²` for every `k` and vanishes
outside the ball of radius `1/4`. -/
theorem casc_iii_ereg {W : LemmaSWindows} {Lc : CascadeLetters} {P : DesignParams}
    {B : ProfileBounds} {ε N1 : ℝ} {k : ℕ → ℕ} {S : SkeletonReadout} {m : ℕ}
    {Cb Cprime cj CRc : ℕ → ℝ} {K : ℝ} {Θb Ψb : ℝ → R2 → ℝ} {LC : LevelTableCoeffs}
    {rfrak : ℕ → ℝ} {L : LayerCoeffs} {Minv : ℝ → Mat2} {ah bh : ℝ → ℝ}
    {Sc : CascadeClasses.Scales} {Y : ℕ → LevelPair}
    (hhyp :
      CascadeLemmaHyp W Lc P B ε N1 k S m Cb Cprime cj CRc K Θb Ψb LC rfrak L Minv ah bh Sc Y)
    {M Mi : ℝ → Mat2}
    (hMi : ContDiffOn ℝ ∞ Mi (Ioo 0 S.Tstar))
    (hagree : ∀ t ∈ S.Iwin m, M t = S.M m t ∧ Mi t = S.Minv m t) :
    (∀ kk : ℕ, ContDiffOn ℝ kk (fun z : ℝ × R2 ↦ layerE P N1 k S m L Y z.1 z.2)
      (Ico 0 S.Tstar ×ˢ univ)) ∧
    (∀ t ∈ Ico 0 S.Tstar, ∀ x : R2, 1 / 4 < ‖x‖ → layerE P N1 k S m L Y t x = 0) := by
  obtain ⟨hcasc, -, hLS, -, -, hset⟩ := hhyp
  have hbase := hcasc.base
  obtain ⟨⟨ht0, htin, hT, hell, -, -⟩, -, -, -, -⟩ := hLS
  have hdata := hset.data
  have hfam := hset.family
  have heqs := hfam.eqs
  set D := Sc.toFrame
  set Jm := J k m
  have hcdom : D.cdom = Ioo 0 S.Tstar := by
    change Ioo D.t0 D.Tstar = Ioo 0 S.Tstar; rw [ht0, hT]
  have hV : ∀ n ≤ Jm, ContDiffOn ℝ ∞ (lvV Y n) D.slab := fun n hn ↦ hfam.smoothV hn
  have hΨ : ∀ n ≤ Jm, ContDiffOn ℝ ∞ (PsiLv L Y n) D.slab := fun n hn ↦ by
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
  have heV : CascadeClasses.Early D.tin (Fields.sumUpTo Jm (lvV Y)) :=
    earlyT_sumUpTo fun n hn ↦ (hlv n hn).1
  have heΨ : CascadeClasses.Early D.tin (Fields.sumUpTo Jm (PsiLv L Y)) :=
    earlyT_sumUpTo fun n hn ↦ LayerResidualEarly.early_psiL L (hlv n hn).2
  have hMi' : ContDiffOn ℝ ∞ Mi D.cdom := by rw [hcdom]; exact hMi
  have hζh : ContDiffOn ℝ ∞ (fun t ↦ covec (Mi t) (S.p m)) (Ioo D.t0 D.Tstar) :=
    CascadeIForcesRegAux.cd_covecVec hMi' _
  have hagreeI : ∀ t ∈ Ico D.tin D.Tstar, S.Minv m t = Mi t ∧
      S.zeta m t = covec (Mi t) (S.p m) := by
    intro t ht
    have ht' : t ∈ S.Iwin m := by rw [htin, hT] at ht; exact ht
    obtain ⟨-, h2⟩ := hagree t ht'
    exact ⟨h2.symm, by rw [hbase.zeta_eq ht', h2]⟩
  have hΦω := CascadeIForcesRegAux.cd_Eomega D (N P N1 m) hMi' (S.p m) hV hΨ
  have hωnat := contDiffOn_natural_of_early D.t0_lt_tin hΦω
    (LayerResidualEarly.Eomega_early heV heΨ _ _ _) (N := N P N1 m) hζh hMi'
  have hωeq : ∀ t, t < S.Tstar → ∀ x, layerE P N1 k S m L Y t x
      = CascadeClasses.natural (N P N1 m) (fun τ ↦ covec (Mi τ) (S.p m)) Mi
          (Planar.Eomega (N P N1 m) Mi (S.p m)
            (Fields.sumUpTo Jm (lvV Y)) (Fields.sumUpTo Jm (PsiLv L Y))) (t, x) := by
    intro t ht x
    have ht' : t < D.Tstar := by rw [hT]; exact ht
    exact natural_congr_of_early (LayerResidualEarly.Eomega_early heV heΨ _ _ _)
        (LayerResidualEarly.Eomega_early heV heΨ _ _ _)
      (fun τ hτ ↦ (hagreeI τ hτ).2) (fun τ hτ ↦ (hagreeI τ hτ).1)
      (fun z _ hz2 ↦ Eomega_congr_of_early heV heΨ _ (fun τ hτ ↦ (hagreeI τ hτ).1) _ z hz2)
      ht' x
  have hTeq : D.Tstar = S.Tstar := hT
  have hωcd : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ layerE P N1 k S m L Y z.1 z.2)
      (Ico 0 S.Tstar ×ˢ univ) :=
    contDiffOn_Ico_of_congr (by rw [← hTeq]; exact hωnat) hωeq
  have hplant : ∀ t : ℝ, t ≤ S.tIn m → ∀ x : R2, layerE P N1 k S m L Y t x = 0 := by
    intro t ht x
    have ht' : t ≤ D.tin := by rw [htin]; exact ht
    exact natural_eq_zero_of_earlyT
        (LayerResidualEarly.Eomega_early heV heΨ (N P N1 m) (S.Minv m) (S.p m))
      (N P N1 m) (S.zeta m) (S.Minv m) ht' x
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
    · exact hplant t hlt.le x
    · have htube : tube (S.Minv m t) (ell P N1 m) ⊆ Metric.closedBall (0 : R2) (1 / 4) :=
        (hcasc.h6.1 t ⟨hge, ht.2⟩).2.2.2.2.2.2.1
      have hxt : x ∉ tube (S.Minv m t) (ell P N1 m) := fun hxt ↦
        not_le.2 hx (by simpa using htube hxt)
      rw [← hell] at hxt
      exact natural_eq_zero_off_tube hoffΦ _ _ _ t hxt
  exact ⟨fun kk ↦ hωcd.of_le (by exact_mod_cast le_top), hsuppE⟩

end AffineCore.Construction.Cascade.CascIIIERegAux
