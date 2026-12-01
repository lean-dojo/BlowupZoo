/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Cascade.Construction.LevelSettingFacets

import AffineCore.Cascade.Construction.CascIIIThetaAux
import AffineCore.Cascade.Construction.CascIIIOmegaAux
import AffineCore.Cascade.Construction.CascIIIFinalAux
import AffineCore.Cascade.Construction.CascIIISourcesAux
import AffineCore.Cascade.Construction.CascIIIIdentAux
import AffineCore.Cascade.Construction.CascIIIERegAux
public import AffineCore.Cascade.Construction.CascIIICompAux
import AffineCore.Cascade.Construction.CascIIIOmega2Aux
import AffineCore.Cascade.Construction.CascadeIForcesRegAux
import AffineCore.Cascade.Construction.HypFacets
import AffineCore.Cascade.Construction.CascIIILettersAux
import AffineCore.Cascade.Construction.CascIIIPrepAux
import AffineCore.Cascade.Construction.CascIIIOmegaMassageAux
import AffineCore.Cascade.Proofs.ClassAlgebra
import AffineCore.Cascade.Proofs.LevelExpansion
import AffineCore.Cascade.Proofs.LevelBounds
import AffineCore.Cascade.Proofs.LevelStructure
import AffineCore.Cascade.Proofs.LiftBound
import AffineCore.Cascade.Proofs.HattedFrameAtExistsClosed

/-!
# Part (iii) of the cascade lemma, closed form

`casc_iii_closed_of` proves `cascadeLemma_iii_closed`, the bound `N_m^(-1/2)` on the space-time
`C^k` norms of the temperature force and of each component of the velocity force of a layer, for
every `k ≤ k_m`. It combines Lemma 5.5 (the force rows), Proposition 5.7 (uniform bounds and the
vanishing of the odd means), Lemma 5.8 (b) through hatted frames, Lemma 5.2 (f), and bounds `Rθ`,
`Rω` on the ramp rows supplied as hypotheses, through `CascIIIFinalAux.casc_iii_final`.
-/

public section

noncomputable section
open Real Set
open scoped ContDiff Topology ENNReal

namespace AffineCore.Construction.Cascade.CascIIIClosedAux

open AffineCore AffineCore.Cascade AffineCore.CascadeClasses
  AffineCore.Construction.Cascade.CascIIITableAux
  AffineCore.Construction.Cascade.CascIIIThetaAux AffineCore.Construction.Cascade.CascIIIOmegaAux
  AffineCore.Construction.Cascade.CascIIIFinalAux AffineCore.Construction.Cascade.CascIIISourcesAux
  AffineCore.Construction.Cascade.CascIIIIdentAux AffineCore.Construction.Cascade.CascIIIERegAux
  AffineCore.Construction.Cascade.CascIIICompAux AffineCore.Construction.Cascade.CascIIIOmega2Aux

/-- Proposition 5.7 (ii) gives zero `s` mean of the vorticity source of every odd level
`1 ≤ n ≤ 2J + 4`. -/
private theorem casc_iii_cl_oddMeans {D : CascadeClasses.Frame} {L : LayerCoeffs} {J : ℕ}
    {Y : ℕ → LevelPair} (h : LevelStructure D L J Y) :
    ∀ n : ℕ, 1 ≤ n → n ≤ 2 * J + 4 → Odd n →
      ∀ z ∈ D.slab, CascadeClasses.smean (AffineCore.Cascade.Stomega L Y n) z = 0 :=
  fun n h1 h2 hodd ↦ ((h.2.2.2.2.1 n h1 h2).2 hodd)

/-- Part (iii) of the cascade lemma, given nonnegative per-stage bounds `Rθ`, `Rω` on the ramp rows
of the temperature and vorticity forces. The proof combines Lemmas 5.2 (f), 5.5 and 5.8 (b),
Proposition 5.7 and the hatted frames. -/
theorem casc_iii_closed_of
    {Rθ Rω : ℝ → ProfileBounds → (ℕ → ℝ) → ℕ → ℝ}
    (hRθ : ∀ ε B Cp kk, 0 ≤ Rθ ε B Cp kk) (hRω : ∀ ε B Cp kk, 0 ≤ Rω ε B Cp kk)
    (hP1 : ∀ (W : StageWindows) (Lc : CascadeLetters) (P : DesignParams) (B : ProfileBounds)
    (ε N1 : ℝ) (k : ℕ → ℕ) (S : SkeletonReadout) (m : ℕ) (Cb Cprime cj CRc : ℕ → ℝ) (K : ℝ)
    (Θb Ψb : ℝ → BoussinesqBlowup.R2 → ℝ) (LC : LevelTableCoeffs) (rfrak : ℕ → ℝ) (L : LayerCoeffs)
    (Minv : ℝ → Mat2) (ah bh : ℝ → ℝ) (Sc : CascadeClasses.Scales) (Y : ℕ → LevelPair),
    CascadeLemmaHyp W Lc P B ε N1 k S m Cb Cprime cj CRc K Θb Ψb LC rfrak L Minv ah bh Sc Y →
      ∀ kk : ℕ, kk ≤ k m →
        CascadeClasses.YMem Sc.toFrame (fun _ ↦ 1)
            (Rθ ε B Cprime kk * (Sc.N ^ (-((k m : ℕ) : ℝ) - 6) * Sc.toFrame.piL)) kk
            (AffineCore.Cascade.SthetaRamp L Y) ∧
          CascadeClasses.YMem Sc.toFrame (fun _ ↦ 1)
            (Rω ε B Cprime kk * (Sc.N ^ (-((k m : ℕ) : ℝ) - 5) * Sc.toFrame.piL)) kk
            (AffineCore.Cascade.SomegaRamp L Y)) :
    cascadeLemma_iii_closed := by
  have h52f : ClassAlgebraStatement := AffineCore.Cascade.ClassAlgebraStatement.proof
  have h55 : LevelExpansionStatement := AffineCore.Cascade.LevelExpansionStatement.proof
  have h57 : LevelBoundsStatement := AffineCore.Cascade.LevelBoundsStatement.proof
  have h57ii : LevelStructureStatement := AffineCore.Cascade.LevelStructureStatement.proof
  have h58b : LiftBoundStatement := AffineCore.Cascade.LiftBoundStatement.proof
  have hHF : HattedFrameAtExistsClosed := AffineCore.Cascade.HattedFrameAtExistsClosed.proof
  intro W Lc A Cb P B ε Cprime cj CRc
  obtain ⟨LC, hLC, Nstar₁, H57⟩ := h57 W Lc A Cb P B ε Cprime cj CRc
  obtain ⟨Nstar₂, H57ii⟩ := h57ii W Lc A Cb P B ε Cprime cj CRc
  set Ybr : ℝ := max 1 W.CTheta
  have hYbr1 : 1 ≤ Ybr := le_max_left _ _
  have hYbr0 : 0 ≤ Ybr := zero_le_one.trans hYbr1
  set rfrak : ℕ → ℝ := fun kk ↦ 2 * Ybr + casc_iii_o2_M2of W B Cb Cprime kk * Ybr ^ 2
    + Rθ ε B Cprime kk + Rω ε B Cprime kk with hrf
  have hM2 : ∀ kk, 0 ≤ casc_iii_o2_M2of W B Cb Cprime kk := fun kk ↦
    casc_iii_o2_M2of_nonneg _ _ _ _ kk
  have hr : ∀ kk, 0 ≤ rfrak kk := fun kk ↦ by
    have := hM2 kk; have := hRθ ε B Cprime kk; have := hRω ε B Cprime kk
    simp only [hrf]; positivity
  refine ⟨LC, hLC, rfrak, hr, max Nstar₁ Nstar₂, ?_⟩
  intro N1 k S hStd hLcV _ hN1 m hm K Θb Ψb L Minv ah bh Sc Y hhyp
  have hW : W.Valid := hStd.skel.valid
  obtain ⟨hcas, -, hSc, hpins, hYs, hset⟩ := id hhyp
  have hbase := hcas.base
  obtain ⟨hK0, hCR, hCb0, hxmono, hkmQ, hN, _, hT, htin, _, hσ, hYs', hH0⟩ :=
    casc_iii_let_aux.casc_iii_let_letters hLcV hSc hbase hYs
  have h57m := H57 N1 k S hStd hLcV ((le_max_left _ _).trans hN1) m hm K _ L Minv ah bh Sc Y
    hbase hSc hpins hYs hset
  have sources := casc_iii_src_sources hLC hSc h57m
  have h57iim := (H57ii N1 k S hStd hLcV ((le_max_right _ _).trans hN1) m hm K _ L Minv ah bh
    Sc).1 Y hbase hSc hpins hYs hset
  have hodd := casc_iii_cl_oddMeans h57iim
  obtain ⟨M, Mi, hMs, hMis, hHat, hagree⟩ := hHF W Lc P B ε N1 k S m Cb Cprime cj CRc K _ hbase
  have h58 := h58b.2 W Lc P B ε N1 k S m Cb Cprime cj CRc K _ M Mi Sc hbase hSc hHat
  have hcomp := casc_iii_cmp_hcomp hSc h58
  have ereg := casc_iii_ereg hhyp hMis hagree
  have hcdom : Sc.toFrame.cdom = Ioo 0 S.Tstar := by
    change Ioo Sc.toFrame.t0 Sc.toFrame.Tstar = Ioo 0 S.Tstar
    rw [hT, show Sc.toFrame.t0 = 0 from hSc.1.1]
  have hMi' : ContDiffOn ℝ ∞ Mi Sc.toFrame.cdom := by rw [hcdom]; exact hMis
  have hζ' : ContDiffOn ℝ ∞ (fun t ↦ TwoScale.covec (Mi t) (S.p m)) Sc.toFrame.cdom :=
    CascadeIForcesRegAux.cd_covecVec hMi' _
  have hLN : L.N ≠ 0 := hset.data.N_ne
  have hLσ : L.sigma ≠ 0 := hset.data.sigma_ne
  have hLNeq : L.N = N P N1 m := hpins.1
  have hLσeq : L.sigma = S.sigma (m - 1) := hpins.2.1
  refine casc_iii_final P N1 k S m L Y Sc hN
    (Kk := masterK Lc.cK CRc (Cbar Cb) rfrak LC) (CRc := CRc)
    (fun kk _ ↦ casc_iii_one_le_masterK hK0 hCR hr (Cbar Cb) LC hLC kk) hCR hH0 ?_ ?_ ?_
  · intro kk hkk
    obtain ⟨hrampθ, -⟩ := hP1 W Lc P B ε N1 k S m Cb Cprime cj CRc K Θb Ψb LC rfrak L Minv ah bh
      Sc Y hhyp kk hkk
    have hvan := CascIIIPrepAux.casc_iii_prep_theta_vanish htin hrampθ
      (fun n hn ↦ (sources kk hkk n hn).1)
    have hid := casc_iii_id_theta h55 hhyp hHat hvan
    have hb := casc_iii_theta_bound Sc (N P N1 m) hζ' hMi' hK0 hCR hr hCb0 LC hLC hYbr0 hYs'
      hkk hkmQ (hxmono kk hkk) (k := kk) (km := k m)
      (by simp only [hrf]; nlinarith [hM2 kk, hRθ ε B Cprime kk, hRω ε B Cprime kk, hYbr0])
      (by simp only [hrf]; nlinarith [hM2 (k m), hRθ ε B Cprime (k m), hRω ε B Cprime (k m),
        hYbr0])
      (hH0 (k m) le_rfl) (hcomp kk hkk) (hRθ ε B Cprime kk)
      (by simp only [hrf]; nlinarith [hM2 kk, hRω ε B Cprime kk, hYbr0])
      le_rfl hrampθ (fun n hn ↦ (sources kk hkk n hn).1)
      (g := layerFTheta P N1 k S m L Y)
      (fun t ht x ↦ by
        rw [hT] at ht
        rw [hid t ht x, CascIIIPrepAux.casc_iii_prep_theta_massage k m L Y])
    rw [hT] at hb
    exact hb
  · intro kk hkk
    obtain ⟨-, hrampω⟩ := hP1 W Lc P B ε N1 k S m Cb Cprime cj CRc K Θb Ψb LC rfrak L Minv ah bh
      Sc Y hhyp kk hkk
    obtain ⟨Φ, hΦ, hΦS, hΦeq⟩ := casc_iii_o2_main h52f W Lc P B ε N1 k S m Cb Cprime cj CRc K Θb Ψb
      LC rfrak L Minv ah bh Sc Y hW hhyp kk hkk
    have hvan := CascIIIPrepAux.casc_iii_prep_omega_vanish htin hLN hLσ hrampω
      (fun n hn ↦ (sources kk hkk n hn).2)
    have hid := casc_iii_id_omega h55 hhyp hHat hvan
    have hplant : ∀ z : CascadeClasses.P3, z.1 ≤ S.tIn m → AffineCore.Cascade.SomegaRamp L Y z = 0
        ∧ Φ z = 0 ∧ ∀ n, 1 ≤ n → n ≤ 2 * J k m + 4 →
          AffineCore.Cascade.Stomega L (truncLv Y (J k m + 1)) n z = 0 ∧
          CascadeClasses.smean (AffineCore.Cascade.Stomega L (truncLv Y (J k m + 1)) n) z = 0 := by
      intro z hz
      have hz' : z.1 ≤ Sc.toFrame.tin := by rw [htin]; exact hz
      refine ⟨hrampω.vanish z hz', hΦ.vanish z hz', fun n h1 h2 ↦ ?_⟩
      have hn : n ∈ Finset.Ico 1 (4 * k m + 21) := Finset.mem_Ico.2 ⟨h1, by unfold J at h2; omega⟩
      have hm := (sources kk hkk n hn).2
      exact ⟨hm.vanish z hz', (hm.smean (fun _ ht ↦ Sc.toFrame.wt_nonneg ht)
        (hm.amp_nonneg Sc.toFrame.weight_wt)).vanish z hz'⟩
    have hmass := CascIIIOmegaMassageAux.casc_iii_om_main (N P N1 m)
      (fun τ ↦ TwoScale.covec (Mi τ) (S.p m)) Mi hSc hLN hLσ
      (fun n h1 h2 hodd' z hz ↦ hodd n h1 h2 hodd' z hz) hΦeq hplant
    have hLNσ : L.N / L.sigma = Sc.N / Sc.sigma := by rw [hLNeq, hLσeq, hN, hσ]
    have hb := casc_iii_omega_bound Sc (N P N1 m) hζ' hMi' hK0 hCR hr hCb0 LC hLC hYbr1 hYs'
      hkk hkmQ (hxmono kk hkk) (hM2 kk) (k := kk) (km := k m)
      (by simp only [hrf]; nlinarith [hRθ ε B Cprime kk, hRω ε B Cprime kk])
      (by simp only [hrf]; nlinarith [hM2 (k m), hRθ ε B Cprime (k m), hRω ε B Cprime (k m),
        hYbr0])
      (hH0 (k m) le_rfl) (hcomp kk hkk) (hRω ε B Cprime kk)
      (by simp only [hrf]; nlinarith [hM2 kk, hRθ ε B Cprime kk, hYbr0])
      le_rfl hrampω (le_of_eq rfl) hΦ (hΦS)
      (fun n hn ↦ (sources kk hkk n (Finset.Ico_subset_Ico_left (by omega) hn)).2)
      (g := layerE P N1 k S m L Y)
      (fun t ht x ↦ by
        rw [hT] at ht
        rw [hid t ht x, hmass t ht x, hLNσ])
    rw [hT] at hb
    exact hb
  · intro kk _ j
    exact ((hbase.h7 kk).2 (layerE P N1 k S m L Y) (ereg.1 kk) ereg.2).2.2 j

end AffineCore.Construction.Cascade.CascIIIClosedAux
