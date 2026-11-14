/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Cascade.Statement.Main
import AffineCore.Cascade.Construction.HypFacets
import AffineCore.Cascade.Construction.LayerHypsOfAux
import AffineCore.Cascade.Construction.LevelSettingFacets
import AffineCore.Cascade.Construction.CascadeIForcesAux
import AffineCore.Cascade.Construction.CascIOwnedGlueAux
import AffineCore.Cascade.Construction.CascIOwnedVanishAux

/-!
# The layer forces as lifts of the force rows

For part (iii), the temperature force and the vorticity residual of a layer are written, on
`[0, T*)`, as lifts of the force rows of Lemma 5.5 through the hatted frame (`casc_iii_id_theta`,
`casc_iii_id_omega`). After planting this is Lemma 5.5 itself, and before planting both sides vanish
because the summed levels do (`casc_iii_id_planted`). The residuals only depend on `Minv` at the
point and near it.
-/

public section

noncomputable section
open Set Filter Topology

namespace AffineCore.Construction.Cascade.CascIIIIdentAux

open BoussinesqBlowup AffineCore.Cascade AffineCore.TwoScale AffineCore.Planar
open AffineCore.CascadeClasses (dd dirA natural dperp Js brA)

/-- The temperature residual at `z` only depends on `Minv` at time `z.1`. -/
private theorem casc_iii_id_Etheta_congr {Nf : ℝ} {M Mi1 Mi2 : ℝ → Mat2} {p : R2} {G : ℝ → R2}
    {V Ψ : ℝ × ℝ × R2 → ℝ} {z : ℝ × ℝ × R2} (h : Mi1 z.1 = Mi2 z.1) :
    Etheta Nf M Mi1 p G V Ψ z = Etheta Nf M Mi2 p G V Ψ z := by
  simp only [Etheta, h]

/-- The vorticity residual at `z` only depends on `Minv` at `z.1` and on the Laplacian in natural
coordinates near `z`. -/
private theorem casc_iii_id_Eomega_congr {Nf : ℝ} {Mi1 Mi2 : ℝ → Mat2} {p : R2}
    {V Ψ : ℝ × ℝ × R2 → ℝ} {z : ℝ × ℝ × R2} (hz : Mi1 z.1 = Mi2 z.1)
    (hF : (fun q : ℝ × ℝ × R2 ↦ DeltaNMAt Nf (Mi1 q.1) p Ψ q)
      =ᶠ[𝓝 z] (fun q ↦ DeltaNMAt Nf (Mi2 q.1) p Ψ q)) :
    Eomega Nf Mi1 p V Ψ z = Eomega Nf Mi2 p V Ψ z := by
  simp only [Eomega, brN, Js, brA, dperp, dT, dS, dA, CascadeClasses.dd, hF.fderiv_eq, hz]

/-- The lift through the readout frame equals the lift through another frame with the same `Minv` at
time `t`, when the lifted functions agree at the lifted point. -/
private theorem casc_iii_id_natural_frames {Nf : ℝ} {ζ : ℝ → R2} {Mi1 Mi2 : ℝ → Mat2} {p : R2}
    {Φ Φ' : ℝ × ℝ × R2 → ℝ} {t : ℝ} {x : R2} (hζ : ζ t = covec (Mi1 t) p) (hM : Mi2 t = Mi1 t)
    (hΦ : Φ (t, Nf * inner ℝ (ζ t) x, Mi1 t x) = Φ' (t, Nf * inner ℝ (ζ t) x, Mi1 t x)) :
    natural Nf ζ Mi1 Φ (t, x) = natural Nf (fun τ ↦ covec (Mi2 τ) p) Mi2 Φ' (t, x) := by
  simp only [natural, hM]
  rw [← hζ]
  exact hΦ

/-- Points near `z` have time in `(tin, T*)` when `z` does. -/
private theorem casc_iii_id_eventually_mem {tin Tstar : ℝ} {z : ℝ × ℝ × R2}
    (hz : z.1 ∈ Ioo tin Tstar) :
    ∀ᶠ q in 𝓝 z, q.1 ∈ Ioo tin Tstar :=
  (continuous_fst.continuousAt (x := z)).preimage_mem_nhds (isOpen_Ioo.mem_nhds hz)

/-- The cascade lemma hypotheses give the level setting of layer `m`, the slab, window and planting
time of the layer frame, `N` and `p` of the layer, and the agreement of `Minv`, `ζ` and the hatted
`Mi` with the readout on the window. -/
private theorem casc_iii_id_data {W : LemmaSWindows} {Lc : CascadeLetters} {P : DesignParams}
    {B : ProfileBounds} {ε N1 : ℝ} {k : ℕ → ℕ} {S : SkeletonReadout} {m : ℕ}
    {Cb Cprime cj CRc : ℕ → ℝ} {K : ℝ} {Θb Ψb : ℝ → R2 → ℝ} {LC : LevelTableCoeffs}
    {rfrak : ℕ → ℝ} {L : LayerCoeffs} {Minv : ℝ → Mat2} {ah bh : ℝ → ℝ}
    {Sc : CascadeClasses.Scales} {Y : ℕ → LevelPair} {M Mi : ℝ → Mat2}
    (hhyp :
      CascadeLemmaHyp W Lc P B ε N1 k S m Cb Cprime cj CRc K Θb Ψb LC rfrak L Minv ah bh Sc Y)
    (hHat : HattedFrameAt P N1 k S m M Mi) :
    LevelSetting Sc.toFrame L (S.M m) Minv (S.zeta m) (S.Gbelow P N1 k m) (S.ramp P N1 k m)
        (S.Theta m) (S.OmegaHat P N1 m) (fun t ↦ S.ramp P N1 k m t * S.Theta m t)
        (fun t ↦ S.ramp P N1 k m t * S.OmegaHat P N1 m t) P.F P.fBump ah bh (J k m) Y
      ∧ (Sc.toFrame.slab = {z : CascadeClasses.P3 | 0 < z.1 ∧ z.1 < S.Tstar}
          ∧ Sc.toFrame.I = S.Iwin m ∧ 0 < S.tIn m ∧ Sc.toFrame.tin = S.tIn m)
      ∧ (L.N = N P N1 m ∧ L.p = S.p m)
      ∧ (∀ t ∈ S.Iwin m, Minv t = S.Minv m t)
      ∧ (∀ t ∈ S.Iwin m, S.zeta m t = covec (S.Minv m t) (S.p m) ∧ Mi t = S.Minv m t) := by
  obtain ⟨hcas, -, hSc, hpins, -, hset⟩ := hhyp
  obtain ⟨h0, h1, h2, -⟩ := LayerHypsOfAux.scales_split hSc
  obtain ⟨hN, -, hp, hpin⟩ := hpins
  refine ⟨hset, ⟨?_, ?_, hcas.base.tIn_pos, h1⟩, ⟨hN, hp⟩, fun t ht ↦ (hpin t ht).1,
    fun t ht ↦ ⟨hcas.base.zeta_eq ht, (hHat.2.2.2.2.2 t ht).2⟩⟩
  · ext z
    simp only [CascadeClasses.Frame.slab, Set.mem_ofPred_eq]
    rw [show Sc.toFrame.t0 = Sc.t0 from rfl, show Sc.toFrame.Tstar = Sc.Tstar from rfl, h0, h2]
  · change Ico Sc.toFrame.tin Sc.toFrame.Tstar = Ico (S.tIn m) S.Tstar
    rw [show Sc.toFrame.tin = Sc.tin from rfl, show Sc.toFrame.Tstar = Sc.Tstar from rfl, h1, h2]

/-- In a level setting, the summed temperatures and stream functions vanish before planting. -/
private theorem casc_iii_id_planted {D : CascadeClasses.Frame} {L : LayerCoeffs} {M Minv : ℝ → Mat2}
    {ζ G : ℝ → R2} {w Θ Ωh PΘ PΩ F : ℝ → ℝ} {f : R2 → ℝ} {ah bh : ℝ → ℝ} {Jl : ℕ}
    {Y : ℕ → LevelPair} (hset : LevelSetting D L M Minv ζ G w Θ Ωh PΘ PΩ F f ah bh Jl Y) :
    (∀ z : CascadeClasses.P3, z.1 ≤ D.tin → Fields.sumUpTo Jl (lvV Y) z = 0) ∧
      (∀ z : CascadeClasses.P3, z.1 ≤ D.tin → Fields.sumUpTo Jl (PsiLv L Y) z = 0) := by
  have heqs := hset.family.eqs
  have h0 : CascadeClasses.Early D.tin (lvV Y 0)
      ∧ CascadeClasses.Early D.tin (lvW Y 0) := by
    constructor
    · rw [heqs.level0V]
      exact CascadeIForcesAux.earlyT_prod (fun t ht ↦ (hset.data.products_zero t ht).1) F _
    · rw [heqs.level0W]
      exact CascadeIForcesAux.earlyT_prod (fun t ht ↦ (hset.data.products_zero t ht).2) F _
  have hlv := CascadeIForcesAux.earlyT_lv_levels (L := L) h0 heqs.solves
  exact ⟨CascadeIForcesAux.earlyT_sumUpTo fun n hn ↦ (hlv n hn).1,
    CascadeIForcesAux.earlyT_sumUpTo fun n hn ↦ LayerResidualEarly.early_psiL L (hlv n hn).2⟩

/-- Given Lemma 5.5, on `[0, T*)` the temperature force of the layer is the lift of the temperature
force row through the hatted frame. -/
theorem casc_iii_id_theta (h55 : LevelExpansionStatement) {W : LemmaSWindows} {Lc : CascadeLetters}
    {P : DesignParams} {B : ProfileBounds} {ε N1 : ℝ} {k : ℕ → ℕ} {S : SkeletonReadout} {m : ℕ}
    {Cb Cprime cj CRc : ℕ → ℝ} {K : ℝ} {Θb Ψb : ℝ → R2 → ℝ} {LC : LevelTableCoeffs}
    {rfrak : ℕ → ℝ} {L : LayerCoeffs} {Minv : ℝ → Mat2} {ah bh : ℝ → ℝ}
    {Sc : CascadeClasses.Scales} {Y : ℕ → LevelPair} {M Mi : ℝ → Mat2}
    (hhyp :
      CascadeLemmaHyp W Lc P B ε N1 k S m Cb Cprime cj CRc K Θb Ψb LC rfrak L Minv ah bh Sc Y)
    (hHat : HattedFrameAt P N1 k S m M Mi)
    (hvan : ∀ z : CascadeClasses.P3, z.1 ≤ S.tIn m →
      AffineCore.Cascade.SthetaRamp L Y z
        + (∑ n ∈ Finset.Icc 1 (J k m),
            CascadeClasses.smean (AffineCore.Cascade.Stheta L (truncLv Y (J k m + 1)) n) z)
        + ∑ g ∈ Finset.Ioc (J k m) (2 * J k m + 4),
            AffineCore.Cascade.Stheta L (truncLv Y (J k m + 1)) g z = 0) :
    ∀ t ∈ Ico 0 S.Tstar, ∀ x : R2,
      layerFTheta P N1 k S m L Y t x
        = natural (N P N1 m) (fun τ ↦ covec (Mi τ) (S.p m)) Mi
            (fun z ↦ AffineCore.Cascade.SthetaRamp L Y z
              + (∑ n ∈ Finset.Icc 1 (J k m),
                  CascadeClasses.smean (AffineCore.Cascade.Stheta L (truncLv Y (J k m + 1)) n) z)
              + ∑ g ∈ Finset.Ioc (J k m) (2 * J k m + 4),
                  AffineCore.Cascade.Stheta L (truncLv Y (J k m + 1)) g z)
            (t, x) := by
  obtain ⟨hset, ⟨hslab, hI, htin0, htinS⟩, ⟨hN, hp⟩, hpinM, hagree⟩ := casc_iii_id_data hhyp hHat
  have hId := (h55 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hset).1
  obtain ⟨hVp, hΨp⟩ := casc_iii_id_planted hset
  rw [show Sc.toFrame.tin = S.tIn m from htinS] at hVp hΨp
  have hU := CascIOwnedGlueAux.casc_i_own_g_isOpen_early3 (S.tIn m)
  have hV0 : ∀ q ∈ {q : ℝ × ℝ × R2 | q.1 < S.tIn m}, Fields.sumUpTo (J k m) (lvV Y) q = 0 :=
    fun q hq ↦ hVp q (le_of_lt hq)
  have hΨ0 : ∀ q ∈ {q : ℝ × ℝ × R2 | q.1 < S.tIn m}, Fields.sumUpTo (J k m) (PsiLv L Y) q = 0 :=
    fun q hq ↦ hΨp q (le_of_lt hq)
  intro t ht x
  rcases lt_or_ge t (S.tIn m) with h1 | h1
  · refine Eq.trans ?_
      (hvan ((t, N P N1 m * inner ℝ (covec (Mi t) (S.p m)) x, Mi t x) : CascadeClasses.P3)
        h1.le).symm
    have hq : ((t, N P N1 m * inner ℝ (S.zeta m t) x, S.Minv m t x) : ℝ × ℝ × R2)
        ∈ {q : ℝ × ℝ × R2 | q.1 < S.tIn m} := h1
    exact CascIOwnedVanishAux.casc_i_own_Etheta_eq_zero _ _ _ _ _ _ _ _
      (CascIOwnedGlueAux.casc_i_own_g_fderiv_eq_zero_on hU hV0 hq)
      (CascIOwnedGlueAux.casc_i_own_g_fderiv_eq_zero_on hU hΨ0 hq)
  · have htI : t ∈ S.Iwin m := ⟨h1, ht.2⟩
    obtain ⟨hζ, hMi⟩ := hagree t htI
    refine casc_iii_id_natural_frames hζ hMi ?_
    have hz : ((t, N P N1 m * inner ℝ (S.zeta m t) x, S.Minv m t x) : CascadeClasses.P3)
        ∈ Sc.toFrame.slab := by
      rw [hslab]; exact ⟨htin0.trans_le h1, ht.2⟩
    have h5 := (hId _ hz (by rw [hI]; exact htI)).1
    rw [hN, hp] at h5
    rw [← h5]
    exact casc_iii_id_Etheta_congr (hpinM t htI).symm

/-- Given Lemma 5.5, on `[0, T*)` the vorticity residual of the layer is the lift of the vorticity
force row through the hatted frame. -/
theorem casc_iii_id_omega (h55 : LevelExpansionStatement) {W : LemmaSWindows} {Lc : CascadeLetters}
    {P : DesignParams} {B : ProfileBounds} {ε N1 : ℝ} {k : ℕ → ℕ} {S : SkeletonReadout} {m : ℕ}
    {Cb Cprime cj CRc : ℕ → ℝ} {K : ℝ} {Θb Ψb : ℝ → R2 → ℝ} {LC : LevelTableCoeffs}
    {rfrak : ℕ → ℝ} {L : LayerCoeffs} {Minv : ℝ → Mat2} {ah bh : ℝ → ℝ}
    {Sc : CascadeClasses.Scales} {Y : ℕ → LevelPair} {M Mi : ℝ → Mat2}
    (hhyp :
      CascadeLemmaHyp W Lc P B ε N1 k S m Cb Cprime cj CRc K Θb Ψb LC rfrak L Minv ah bh Sc Y)
    (hHat : HattedFrameAt P N1 k S m M Mi)
    (hvan : ∀ z : CascadeClasses.P3, z.1 ≤ S.tIn m →
      AffineCore.Cascade.SomegaRamp L Y z
        + (∑ n ∈ Finset.Icc 1 (J k m),
            CascadeClasses.smean (AffineCore.Cascade.Somega L (truncLv Y (J k m + 1)) n) z)
        + ∑ g ∈ Finset.Ioc (J k m) (2 * J k m + 4),
            AffineCore.Cascade.Somega L (truncLv Y (J k m + 1)) g z = 0) :
    ∀ t ∈ Ico 0 S.Tstar, ∀ x : R2,
      layerE P N1 k S m L Y t x
        = natural (N P N1 m) (fun τ ↦ covec (Mi τ) (S.p m)) Mi
            (fun z ↦ AffineCore.Cascade.SomegaRamp L Y z
              + (∑ n ∈ Finset.Icc 1 (J k m),
                  CascadeClasses.smean (AffineCore.Cascade.Somega L (truncLv Y (J k m + 1)) n) z)
              + ∑ g ∈ Finset.Ioc (J k m) (2 * J k m + 4),
                  AffineCore.Cascade.Somega L (truncLv Y (J k m + 1)) g z)
            (t, x) := by
  obtain ⟨hset, ⟨hslab, hI, htin0, htinS⟩, ⟨hN, hp⟩, hpinM, hagree⟩ := casc_iii_id_data hhyp hHat
  have hId := (h55 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hset).1
  obtain ⟨hVp, hΨp⟩ := casc_iii_id_planted hset
  rw [show Sc.toFrame.tin = S.tIn m from htinS] at hVp hΨp
  have hU := CascIOwnedGlueAux.casc_i_own_g_isOpen_early3 (S.tIn m)
  have hV0 : ∀ q ∈ {q : ℝ × ℝ × R2 | q.1 < S.tIn m}, Fields.sumUpTo (J k m) (lvV Y) q = 0 :=
    fun q hq ↦ hVp q (le_of_lt hq)
  have hΨ0 : ∀ q ∈ {q : ℝ × ℝ × R2 | q.1 < S.tIn m}, Fields.sumUpTo (J k m) (PsiLv L Y) q = 0 :=
    fun q hq ↦ hΨp q (le_of_lt hq)
  have hΔ0 : ∀ (Mv : ℝ → Mat2), ∀ q ∈ {q : ℝ × ℝ × R2 | q.1 < S.tIn m},
      DeltaNMAt (N P N1 m) (Mv q.1) (S.p m) (Fields.sumUpTo (J k m) (PsiLv L Y)) q = 0 :=
    fun Mv ↦ CascIOwnedGlueAux.casc_i_own_g_DeltaNMAt_eq_zero_on hU hΨ0 (N P N1 m) Mv (S.p m)
  intro t ht x
  rcases lt_or_ge t (S.tIn m) with h1 | h1
  · refine Eq.trans ?_
      (hvan ((t, N P N1 m * inner ℝ (covec (Mi t) (S.p m)) x, Mi t x) : CascadeClasses.P3)
        h1.le).symm
    have hq : ((t, N P N1 m * inner ℝ (S.zeta m t) x, S.Minv m t x) : ℝ × ℝ × R2)
        ∈ {q : ℝ × ℝ × R2 | q.1 < S.tIn m} := h1
    exact CascIOwnedVanishAux.casc_i_own_Eomega_eq_zero _ _ _ _ _ _
      (CascIOwnedGlueAux.casc_i_own_g_fderiv_eq_zero_on hU hV0 hq)
      (CascIOwnedGlueAux.casc_i_own_g_fderiv_eq_zero_on hU hΨ0 hq)
      (CascIOwnedGlueAux.casc_i_own_g_fderiv_eq_zero_on hU (hΔ0 (S.Minv m)) hq)
  · have htI : t ∈ S.Iwin m := ⟨h1, ht.2⟩
    obtain ⟨hζ, hMi⟩ := hagree t htI
    refine casc_iii_id_natural_frames hζ hMi ?_
    have hz : ((t, N P N1 m * inner ℝ (S.zeta m t) x, S.Minv m t x) : CascadeClasses.P3)
        ∈ Sc.toFrame.slab := by
      rw [hslab]; exact ⟨htin0.trans_le h1, ht.2⟩
    have h5 := (hId _ hz (by rw [hI]; exact htI)).2
    rw [hN, hp] at h5
    rw [← h5]
    refine casc_iii_id_Eomega_congr (hpinM t htI).symm
      ((casc_iii_id_eventually_mem (tin := S.tIn m - 1) ⟨by linarith, ht.2⟩).mono ?_)
    intro q hq
    change DeltaNMAt (N P N1 m) (S.Minv m q.1) (S.p m) (Fields.sumUpTo (J k m) (PsiLv L Y)) q
      = DeltaNMAt (N P N1 m) (Minv q.1) (S.p m) (Fields.sumUpTo (J k m) (PsiLv L Y)) q
    rcases lt_or_ge q.1 (S.tIn m) with hq1 | hq1
    · rw [hΔ0 (S.Minv m) q hq1, hΔ0 Minv q hq1]
    · rw [hpinM q.1 ⟨hq1, hq.2⟩]

end AffineCore.Construction.Cascade.CascIIIIdentAux
