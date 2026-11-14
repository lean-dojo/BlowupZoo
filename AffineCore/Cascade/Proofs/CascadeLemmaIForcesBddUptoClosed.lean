/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Cascade.Statement.Main
public import AffineCore.Cascade.Construction.CascadeIBddAux
import AffineCore.Cascade.Construction.CascIBddUptoAux
import AffineCore.Cascade.Construction.CascadeIForcesAux
import AffineCore.Cascade.Construction.CascadeIForcesStageAux
public import AffineCore.Cascade.Construction.CascadeIForcesRegAux
import AffineCore.Cascade.Construction.Lem58BoundAux
import AffineCore.Cascade.Construction.HypFacets
import AffineCore.Cascade.Construction.LevelSettingFacets
import AffineCore.Cascade.Construction.LevelDataOfAux
import AffineCore.Cascade.Proofs.CascadeLemmaISupClosed

/-!
# Cascade lemma (i): finite norms of the forces up to `k_m`

The forces of a layer have finite space-time `C^kk` norms for every `kk ≤ k_m`
(`cascadeLemma_i_forces_bdd_upto_closed.proof`). The rows of Lemma 5.5 are placed in classes through
the uniform level bounds of Proposition 5.7 (i) and the composition bound of Lemma 5.8 (b).
-/

public section

noncomputable section
open Real Set
open scoped ContDiff Topology ENNReal

namespace AffineCore

namespace Cascade

open BoussinesqBlowup TwoScale CascadeClasses
open AffineCore.Construction.Cascade

namespace cascadeLemma_i_forces_bdd_upto_closed.aux

/-- A `Π`-controlled function to order `n` is `Π`-controlled to every lower order. -/
private theorem fb_ctrl_mono {C : ℕ → ℝ} {n n' : ℕ} {t₁ T : ℝ} {f : ℝ → ℝ} {Sz Pg : ℝ}
    (h : Ladders.IsPiControlled C n t₁ T f Sz Pg) (hn : n' ≤ n) :
    Ladders.IsPiControlled C n' t₁ T f Sz Pg :=
  ⟨h.1, fun b hb ↦ h.2 b (hb.trans hn)⟩

/-- The rotation `Mat2.perp` is `Jrot`. -/
private theorem fb_perp_eq_Jrot (v : R2) : Mat2.perp v = Jrot v := rfl

/-- Truncating the level family at `J + 1` does not change the temperature levels below `J + 1`. -/
private theorem fb_lvV_trunc {Y : ℕ → LevelPair} {J n : ℕ} (h : n < J + 1) :
    lvV (truncLv Y (J + 1)) n = lvV Y n := by
  unfold lvV; rw [cascadeLemma_i_sup_closed.aux.c1s_truncLv h]

/-- Truncating at `J + 1` does not change the stream levels below `J + 1`. -/
private theorem fb_PsiLv_trunc (L : LayerCoeffs) {Y : ℕ → LevelPair} {J n : ℕ} (h : n < J + 1) :
    PsiLv L (truncLv Y (J + 1)) n = PsiLv L Y n := by
  unfold PsiLv lvW; rw [cascadeLemma_i_sup_closed.aux.c1s_truncLv h]

/-- Under the base cascade hypotheses, the layer scales and the level setting, the coefficients `κ`,
`c₁` and `c₂` of a layer lie in the time class of every order `n ≤ r*` with nonnegative amplitudes.
-/
private theorem fb_coeff_TMem {W : LemmaSWindows} {Lc : CascadeLetters} {P : DesignParams}
    {B : ProfileBounds}
    {ε N1 : ℝ} {k : ℕ → ℕ} {S : SkeletonReadout} {m : ℕ} {Cb Cprime cj CRc : ℕ → ℝ} {K : ℝ}
    {Kmaster : ℕ → ℝ} {L : LayerCoeffs} {Minv : ℝ → Mat2} {ah bh : ℝ → ℝ} {Sc : Scales}
    {Y : ℕ → LevelPair} (hbase : CascadeHypBase W Lc P B ε N1 k S m Cb Cprime cj CRc K Kmaster)
    (hSc : IsLayerScales P N1 S m Sc)
    (hset : LevelSetting Sc.toFrame L (S.M m) Minv (S.zeta m) (S.Gbelow P N1 k m) (S.ramp P N1 k m)
      (S.Theta m) (S.OmegaHat P N1 m) (fun t ↦ S.ramp P N1 k m t * S.Theta m t)
      (fun t ↦ S.ramp P N1 k m t * S.OmegaHat P N1 m t) P.F P.fBump ah bh (J k m) Y)
    {n : ℕ} (hn : n ≤ rStar k m) :
    ∃ Aκ A₁ A₂ : ℝ, 0 ≤ Aκ ∧ 0 ≤ A₁ ∧ 0 ≤ A₂ ∧
      CascadeClasses.TMem Sc.toFrame (fun _ ↦ 1) Aκ n L.kap ∧
      CascadeClasses.TMem Sc.toFrame (fun _ ↦ 1) A₁ n L.c1 ∧
      CascadeClasses.TMem Sc.toFrame (fun _ ↦ 1) A₂ n L.c2 := by
  obtain ⟨⟨-, htin, hT, -, hpi, -⟩, -, -, -, -⟩ := hSc
  have hdata := hset.data
  have hcoeff := hbase.h2.coeff
  have htimes := hbase.h0p.times
  have hσ : 0 ≤ S.sigma (m - 1) := zero_le_one.trans hbase.h0p.sigma_window.1
  have hPg : 0 ≤ Sc.toFrame.piL := zero_le_one.trans Sc.toFrame.one_le_piL
  have hζhi : 0 ≤ W.zetaHi :=
    (norm_nonneg _).trans (hbase.h2.zeta (S.tIn m) ⟨le_rfl, htimes.2.1⟩).2
  have hCbar : ∀ b ≤ n, Cb b ≤ Cbar Cb (rStar k m) := fun b hb ↦ le_Cbar Cb (hb.trans hn)
  have hCbar0 : 0 ≤ Cbar Cb (rStar k m) := zero_le_one.trans (le_max_left _ _)
  have hκc := fb_ctrl_mono hcoeff.kap hn
  have h1c := fb_ctrl_mono hcoeff.cOne hn
  have h2c := fb_ctrl_mono hcoeff.cTwo hn
  rw [← htin, ← hT, ← hpi] at hκc h1c h2c
  have hsz : 0 ≤ 2 * W.zetaHi * S.sigma (m - 1) * Sc.toFrame.piL :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hζhi) hσ) hPg
  refine ⟨Cbar Cb (rStar k m) * W.zetaHi ^ 2,
    Cbar Cb (rStar k m) * (2 * W.zetaHi * S.sigma (m - 1) * Sc.toFrame.piL),
    Cbar Cb (rStar k m) * W.zetaHi, mul_nonneg hCbar0 (sq_nonneg _), mul_nonneg hCbar0 hsz,
    mul_nonneg hCbar0 hζhi, ?_, ?_, ?_⟩
  · exact LevelDataOfAux.ldo_TMem_of_piControl (D := Sc.toFrame) _ hdata.kap_smooth
      (fun t ht ↦ hdata.kap_eq ht) hκc (sq_nonneg _) hCbar
  · refine LevelDataOfAux.ldo_TMem_of_piControl (D := Sc.toFrame) _ hdata.c1_smooth
      (fun t ht ↦ ?_) h1c hsz hCbar
    change L.c1 t = inner ℝ (Mat2.perp (S.zeta m t)) (S.Gbelow P N1 k m t)
    rw [fb_perp_eq_Jrot]; exact hdata.c1_eq ht
  · exact LevelDataOfAux.ldo_TMem_of_piControl (D := Sc.toFrame) _ hdata.c2_smooth
      (fun t ht ↦ hdata.c2_eq ht) h2c hζhi hCbar

/-- Under the cascade hypotheses and the uniform level bounds of Proposition 5.7 (i), the
temperature and vorticity force rows lie in classes `YMem` of every order `kk ≤ k_m` with finite
amplitudes. -/
private theorem fb_rows_mem {W : LemmaSWindows} {Lc : CascadeLetters} {P : DesignParams}
    {B : ProfileBounds}
    {ε N1 : ℝ} {k : ℕ → ℕ} {S : SkeletonReadout} {m : ℕ} {Cb Cprime cj CRc : ℕ → ℝ} {K : ℝ}
    {Kmaster : ℕ → ℝ} {LC : LevelTableCoeffs} {L : LayerCoeffs} {Minv : ℝ → Mat2} {ah bh : ℝ → ℝ}
    {Sc : Scales} {Y : ℕ → LevelPair} (hLC : LC.CoeffsNonneg)
    (hbase : CascadeHypBase W Lc P B ε N1 k S m Cb Cprime cj CRc K Kmaster)
    (hSc : IsLayerScales P N1 S m Sc)
    (hset : LevelSetting Sc.toFrame L (S.M m) Minv (S.zeta m) (S.Gbelow P N1 k m) (S.ramp P N1 k m)
      (S.Theta m) (S.OmegaHat P N1 m) (fun t ↦ S.ramp P N1 k m t * S.Theta m t)
      (fun t ↦ S.ramp P N1 k m t * S.OmegaHat P N1 m t) P.F P.fBump ah bh (J k m) Y)
    (h57 : LevelBounds Sc.toFrame L (levelGain P N1 m) Sc.Ystar (J k m) (rStar k m)
      (k m) LC (pfrak W Cb) (truncLv Y (J k m + 1)))
    {kk : ℕ} (hkk : kk ≤ k m) :
    (∃ Bg : ℝ, 0 ≤ Bg ∧
      YMem Sc.toFrame (fun _ ↦ 1) Bg kk (CascadeIBddAux.forceRowsTheta L (J k m) Y)) ∧
    (∃ Bg : ℝ, 0 ≤ Bg ∧
      YMem Sc.toFrame (fun _ ↦ 1) Bg kk (CascadeIBddAux.forceRowsOmega L (J k m) Y)) := by
  have hdata := hset.data
  have hJ : J k m = 2 * k m + 8 := rfl
  have hR : rStar k m = 9 * k m + 41 := rfl
  obtain ⟨hlev, -, hsrc, hrem⟩ := h57
  have hV := (hlev 0 (kk + 1) (Nat.zero_le _) (by rw [hR]; omega)).1
  rw [fb_lvV_trunc (Nat.succ_pos _)] at hV
  have hΨ1 := (hlev 0 (kk + 1) (Nat.zero_le _) (by rw [hR]; omega)).2.2.toYMem
  rw [fb_PsiLv_trunc L (Nat.succ_pos _)] at hΨ1
  have hΨ3 := (hlev 0 (kk + 3) (Nat.zero_le _) (by rw [hR]; omega)).2.2.toYMem
  rw [fb_PsiLv_trunc L (Nat.succ_pos _)] at hΨ3
  set As : ℕ → ℝ := fun n ↦
    LC.frakS n kk * Sc.Ystar * levelGain P N1 m ^ n * (Sc.toFrame.piL ^ 2)⁻¹
  have hδ0 : 0 ≤ levelGain P N1 m := by
    unfold levelGain
    exact mul_nonneg (pow_nonneg ((inv_pos.2 hbase.ell_pos).le.trans hbase.h0p.ellInv_le) _)
      (Real.rpow_nonneg (zero_le_one.trans hbase.h0p.reading1.1.le) _)
  have hAs0 : ∀ n, 0 ≤ As n := fun n ↦
    mul_nonneg (mul_nonneg (mul_nonneg (cascadeLemma_i_sup_closed.aux.c1s_calC_nonneg hLC n kk).2.2
      Sc.Ystar_pos.le) (pow_nonneg hδ0 n)) (inv_nonneg.2 (sq_nonneg _))
  have hS : ∀ n, 1 ≤ n → n ≤ 2 * J k m + 4 →
      YMem Sc.toFrame Sc.toFrame.wt (As n) kk (Stheta L (truncLv Y (J k m + 1)) n) ∧
      YMem Sc.toFrame Sc.toFrame.wt (As n) kk (Stomega L (truncLv Y (J k m + 1)) n) := by
    intro n hn1 hn2
    rcases le_or_gt n (J k m) with hle | hgt
    · exact hsrc n kk hn1 hle (by rw [hR]; rw [hJ] at hle; omega)
    · exact hrem n kk hgt hn2 (by rw [hR]; rw [hJ] at hn2; omega)
  obtain ⟨Aκ, A₁, A₂, hAκ, hA₁, hA₂, hkap, hc1, hc2⟩ :=
    fb_coeff_TMem hbase hSc hset (n := kk + 1) (by rw [hR]; omega)
  have hc1' := hc1.mono (fun _ _ ↦ zero_le_one) le_rfl (Nat.le_succ kk)
  have hc2' := hc2.mono (fun _ _ ↦ zero_le_one) le_rfl (Nat.le_succ kk)
  refine ⟨?_, ?_⟩
  · exact CascadeIBddAux.cb_forceRowsTheta_mem Sc.toFrame L (J k m) Y hA₁ hAs0 hV hΨ1
      hc1' (fun n hn1 hn2 ↦ (hS n hn1 hn2).1)
  · exact CascadeIBddAux.cb_forceRowsOmega_mem Sc.toFrame L (J k m) Y hdata.N_ne hdata.sigma_ne
      hAκ hA₂ hAs0 hV hΨ3 hkap hc2' (fun n hn1 hn2 ↦ (hS n hn1 hn2).2)

/-- From Lemma 5.5: the owned residuals `Etheta` and `Eomega` of the truncated level sums vanish
before the planting time and equal the temperature and vorticity force rows on `[t_in, T*)`. -/
theorem fb_pointwise (h55 : LevelExpansionStatement) {P : DesignParams} {N1 : ℝ} {k : ℕ → ℕ}
    {S : SkeletonReadout}
    {m : ℕ} {L : LayerCoeffs} {Minv : ℝ → Mat2} {ah bh : ℝ → ℝ} {Sc : Scales} {Y : ℕ → LevelPair}
    (hSc : IsLayerScales P N1 S m Sc) (hpins : LayerPins P N1 k S m L Minv ah bh)
    (hset : LevelSetting Sc.toFrame L (S.M m) Minv (S.zeta m) (S.Gbelow P N1 k m) (S.ramp P N1 k m)
      (S.Theta m) (S.OmegaHat P N1 m) (fun t ↦ S.ramp P N1 k m t * S.Theta m t)
      (fun t ↦ S.ramp P N1 k m t * S.OmegaHat P N1 m t) P.F P.fBump ah bh (J k m) Y) :
    CascadeClasses.Early Sc.toFrame.tin (Planar.Etheta (N P N1 m) (S.M m) (S.Minv m) (S.p m)
        (S.Gbelow P N1 k m) (Fields.sumUpTo (J k m) (lvV Y)) (Fields.sumUpTo (J k m) (PsiLv L Y))) ∧
    CascadeClasses.Early Sc.toFrame.tin (Planar.Eomega (N P N1 m) (S.Minv m) (S.p m)
        (Fields.sumUpTo (J k m) (lvV Y)) (Fields.sumUpTo (J k m) (PsiLv L Y))) ∧
    (∀ z : P3, Sc.toFrame.tin ≤ z.1 → z.1 < Sc.toFrame.Tstar →
      Planar.Etheta (N P N1 m) (S.M m) (S.Minv m) (S.p m) (S.Gbelow P N1 k m)
        (Fields.sumUpTo (J k m) (lvV Y)) (Fields.sumUpTo (J k m) (PsiLv L Y)) z
      = CascadeIBddAux.forceRowsTheta L (J k m) Y z) ∧
    (∀ z : P3, Sc.toFrame.tin ≤ z.1 → z.1 < Sc.toFrame.Tstar →
      Planar.Eomega (N P N1 m) (S.Minv m) (S.p m)
        (Fields.sumUpTo (J k m) (lvV Y)) (Fields.sumUpTo (J k m) (PsiLv L Y)) z
      = CascadeIBddAux.forceRowsOmega L (J k m) Y z) := by
  obtain ⟨⟨ht0, htin, hT, -, -, -⟩, -, -, -, -⟩ := hSc
  obtain ⟨hLN, -, hLp, hpin⟩ := hpins
  have heV := CascadeIForcesStageAux.sumV_earlyT hset
  have heΨ := CascadeIForcesStageAux.sumPsi_earlyT hset
  have htpos : 0 < Sc.toFrame.tin := by
    have h := Sc.toFrame.t0_lt_tin; rw [ht0] at h; exact h
  have hMI : ∀ t ∈ Ico Sc.toFrame.tin Sc.toFrame.Tstar, S.Minv m t = Minv t := by
    intro t ht; rw [htin, hT] at ht; exact ((hpin t ht).1).symm
  have h55' := (h55 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hset).1
  refine ⟨CascadeIForcesAux.earlyT_Etheta heV heΨ _ _ _ _ _,
    LayerResidualEarly.Eomega_early heV heΨ _ _ _, fun z hz1 hz2 ↦ ?_, fun z hz1 hz2 ↦ ?_⟩
  · have hz : z ∈ Sc.toFrame.slab :=
      ⟨by show Sc.toFrame.t0 < z.1; rw [ht0]; exact htpos.trans_le hz1, hz2⟩
    have h1 := (h55' z hz ⟨hz1, hz2⟩).1
    rw [hLN, hLp] at h1
    rw [CascadeIForcesAux.Etheta_congr_of_early heV heΨ (N P N1 m) (M' := S.M m)
      (fun _ _ ↦ rfl) hMI (S.p m) (S.Gbelow P N1 k m) z hz2]
    exact h1
  · have hz : z ∈ Sc.toFrame.slab :=
      ⟨by show Sc.toFrame.t0 < z.1; rw [ht0]; exact htpos.trans_le hz1, hz2⟩
    have h1 := (h55' z hz ⟨hz1, hz2⟩).2
    rw [hLN, hLp] at h1
    rw [CascadeIForcesAux.Eomega_congr_of_early heV heΨ (N P N1 m) hMI (S.p m) z hz2]
    exact h1

end cascadeLemma_i_forces_bdd_upto_closed.aux

open cascadeLemma_i_forces_bdd_upto_closed.aux CascadeIForcesAux in
/-- Lemma 5.3 (i), finite force norms up to `k_m`, from Lemma 5.5, Proposition 5.7 (i), Lemma 5.8
(b) and the hatted frames. Beyond the threshold, under the cascade hypotheses, the three forces have
finite `cnormST [0, T*) kk` for each `kk ≤ k_m`. -/
theorem cascadeLemma_i_forces_bdd_upto_closed.proof (h55 : LevelExpansionStatement)
    (h57u : LevelBoundsStatement) (h58b : LiftBoundStatement)
    (hHF : HattedFrameAtExistsClosed) : cascadeLemma_i_forces_bdd_upto_closed := by
  intro W Lc A Cb P B ε Cprime cj CRc
  obtain ⟨LC, hLC, Nstar, H57⟩ := h57u W Lc A Cb P B ε Cprime cj CRc
  refine ⟨LC, hLC, fun _ ↦ 0, fun _ ↦ le_rfl, Nstar, ?_⟩
  intro N1 k S hStd hLcV _ hN1 m hm K Θb Ψb L Minv ah bh Sc Y hhyp
  obtain ⟨Mh, Mih, -, hMih, hHat, -⟩ := hHF W Lc P B ε N1 k S m Cb Cprime cj CRc K _ hhyp.1.1
  obtain ⟨hbase, hSc, hpins, hYs, hset, htin, hagree⟩ := CascIBddUptoAux.casc_i_bdd_data hhyp hHat
  have h57at := H57 N1 k S hStd hLcV hN1 m hm K _ L Minv ah bh Sc Y hbase hSc hpins hYs hset
  have h58 := h58b.2 W Lc P B ε N1 k S m Cb Cprime cj CRc K _ Mh Mih Sc hbase hSc hHat
  have hSc' := hSc
  obtain ⟨⟨ht0, -, hT, hell, -, -⟩, -, -, -, -⟩ := hSc'
  obtain ⟨heθ, heω, hpθ, hpω⟩ := fb_pointwise h55 hSc hpins hset
  intro kk hkk
  have hkR : kk ≤ rStar k m := by change kk ≤ 9 * k m + 41; omega
  obtain ⟨⟨Bθ, hBθ, hGθ⟩, ⟨Bω, hBω, hGω⟩⟩ := fb_rows_mem hLC hbase hSc hset h57at hkk
  have hvθ : CascadeClasses.Early Sc.toFrame.tin (CascadeIBddAux.forceRowsTheta L (J k m) Y) :=
    fun z hz ↦ hGθ.vanish z hz
  have hvω : CascadeClasses.Early Sc.toFrame.tin (CascadeIBddAux.forceRowsOmega L (J k m) Y) :=
    fun z hz ↦ hGω.vanish z hz
  have hsecθ : ∀ t ∈ Ico 0 S.Tstar, layerFTheta P N1 k S m L Y t
      = fun x ↦ CascadeClasses.natural (N P N1 m) (S.zeta m) (S.Minv m)
          (CascadeIBddAux.forceRowsTheta L (J k m) Y) (t, x) := by
    intro t ht; funext x
    exact natural_congr_of_early heθ hvθ (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
      (fun z hz1 hz2 ↦ hpθ z hz1 hz2) (hT.symm ▸ ht.2) x
  have hsecω : ∀ t ∈ Ico 0 S.Tstar, layerE P N1 k S m L Y t
      = fun x ↦ CascadeClasses.natural (N P N1 m) (S.zeta m) (S.Minv m)
          (CascadeIBddAux.forceRowsOmega L (J k m) Y) (t, x) := by
    intro t ht; funext x
    exact natural_congr_of_early heω hvω (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
      (fun z hz1 hz2 ↦ hpω z hz1 hz2) (hT.symm ▸ ht.2) x
  have hθ : Planar.cnormST (Ico 0 S.Tstar) kk (layerFTheta P N1 k S m L Y) < ⊤ := by
    rw [SpaceTimeNormFacts.lem_5_8_bound_cnormST_congr hsecθ kk]
    exact CascIBddUptoAux.casc_i_bdd_finite htin hagree hGθ (h58 kk Bθ _ hkR hBθ hGθ).1
  have hω : Planar.cnormST (Ico 0 S.Tstar) kk (layerE P N1 k S m L Y) < ⊤ := by
    rw [SpaceTimeNormFacts.lem_5_8_bound_cnormST_congr hsecω kk]
    exact CascIBddUptoAux.casc_i_bdd_finite htin hagree hGω (h58 kk Bω _ hkR hBω hGω).1
  have hMih' : ContDiffOn ℝ ∞ Mih Sc.toFrame.cdom := by
    change ContDiffOn ℝ ∞ Mih (Ioo Sc.toFrame.t0 Sc.toFrame.Tstar); rw [ht0, hT]; exact hMih
  have hζh := CascadeIForcesRegAux.cd_covecVec hMih' (S.p m)
  have hnat := contDiffOn_natural_of_early (N := N P N1 m) Sc.toFrame.t0_lt_tin
    hGω.smooth hvω hζh hMih'
  have hagI : ∀ t ∈ Ico Sc.toFrame.tin Sc.toFrame.Tstar,
      S.zeta m t = covec (Mih t) (S.p m) ∧ S.Minv m t = Mih t := by
    intro t ht; rw [htin, hT] at ht; exact hagree t ht
  have hEcd : ContDiffOn ℝ kk (fun z : ℝ × R2 ↦ layerE P N1 k S m L Y z.1 z.2)
      (Ico 0 S.Tstar ×ˢ univ) := by
    have hnat' : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ CascadeClasses.natural (N P N1 m)
        (fun t ↦ covec (Mih t) (S.p m)) Mih (CascadeIBddAux.forceRowsOmega L (J k m) Y) (z.1, z.2))
        (Iio S.Tstar ×ˢ (univ : Set R2)) := by rw [← hT]; exact hnat
    refine (contDiffOn_Ico_of_congr hnat' (fun t ht x ↦ ?_)).of_le (by exact_mod_cast le_top)
    change CascadeClasses.natural (N P N1 m) (S.zeta m) (S.Minv m) _ (t, x) = _
    exact natural_congr_of_early heω hvω (fun t ht ↦ (hagI t ht).1) (fun t ht ↦ (hagI t ht).2)
      (fun z hz1 hz2 ↦ hpω z hz1 hz2) (hT.symm ▸ ht) x
  have hEsupp := CascadeIForcesStageAux.layerE_zero_off_quarter hhyp.1 hset htin hell
  have h7 := ((hbase.h7 kk).2 (layerE P N1 k S m L Y) hEcd hEsupp).2.2
  refine ⟨hθ, hω, fun j ↦ ?_⟩
  exact lt_of_le_of_lt (h7 j) (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hω)

end Cascade

end AffineCore
