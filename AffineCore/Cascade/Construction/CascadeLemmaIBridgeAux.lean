/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Cascade.Statement.Main
public import AffineCore.Cascade.Construction.CascadeLemmaIAux
public import AffineCore.Cascade.Construction.LevelsOfLayerAux
import AffineCore.Cascade.Construction.CascIOwnedGlueAux

/-!
# Parity, regularity and mean of a layer, part (i) of the cascade lemma

We identify the statement's layer fields `layerTheta`, `layerPsi` and `layerOmega` with the summed
lifts of `CascadeLemmaIAux`, and prove three parts of part (i) of the cascade lemma: the parity part
`cascadeLemma_i_par` (temperature odd, stream function and vorticity even), the regularity part
`cascadeLemma_i_reg` (smoothness, vanishing before planting and outside the tube) and the mean part
`cascadeLemma_i_mean` (integral zero of the vorticity). The `_of_clb` forms assume framework level
data, the `_of_layer` forms the layer hypotheses.
-/

public section

noncomputable section
open Real Set
open scoped ContDiff Topology
open BoussinesqBlowup (R2)

namespace AffineCore.Construction.Cascade.CascadeLemmaIBridgeAux

open AffineCore.Framework.Cascade AffineCore.CascadeClasses AffineCore.Cascade

/-- The statement's sum of the level temperatures is `Vsum`. -/
private theorem sumUpTo_lvV_clb (Y : ℕ → LevelPair) (J : ℕ) :
    AffineCore.Fields.sumUpTo J (lvV Y) = CascadeLemmaIAux.Vsum Y J := by
  funext z
  simp only [AffineCore.Fields.sumUpTo, lvV, CascadeLemmaIAux.Vsum,
      LevelData.sumV, Finset.range_eq_Ico]

/-- The statement's stream function of level `n` is the framework's `C.Psi kinv`, when `N` and `σ`
match. -/
private theorem psiLv_clb (C : LevelData) (L : LayerCoeffs) (Y : ℕ → LevelPair) (hN : L.N = C.S.N)
    (hσ : L.sigma = C.S.sigma) (n : ℕ) : PsiLv L Y n = C.Psi L.kinv (Y n).2 := by
  funext y
  change (L.N * L.sigma)⁻¹ * (L.kinv y.1 * CascadeClasses.sAnti (Y n).2 y)
    = (C.S.N * C.S.sigma)⁻¹ * (L.kinv y.1 * sAnti (Y n).2 y)
  rw [hN, hσ]

/-- The statement's sum of the level stream functions is `PsiSum`. -/
private theorem sumUpTo_psiLv_clb (C : LevelData) (L : LayerCoeffs) (Y : ℕ → LevelPair)
    (hN : L.N = C.S.N) (hσ : L.sigma = C.S.sigma) (J : ℕ) :
    AffineCore.Fields.sumUpTo J (PsiLv L Y) = CascadeLemmaIAux.PsiSum C L.kinv Y J := by
  funext z
  simp only [AffineCore.Fields.sumUpTo, CascadeLemmaIAux.PsiSum, Finset.range_eq_Ico,
      psiLv_clb C L Y hN hσ]

/-- The layer temperature is `thetaTot` with the frequency, covector and inverse flow map of stage
`m`. -/
private theorem layerTheta_clb (P : AffineCore.DesignParams) (N1 : ℝ) (k : ℕ → ℕ)
    (S : AffineCore.SkeletonReadout)
    (m : ℕ) (Y : ℕ → LevelPair) (t : ℝ) (x : R2) :
    layerTheta P N1 k S m Y t x
      = CascadeLemmaIAux.thetaTot Y (AffineCore.N P N1 m) (S.zeta m) (S.Minv m)
        (AffineCore.J k m) (t, x) := by
  simp only [layerTheta, AffineCore.Fields.thetaOfLevels,
      CascadeLemmaIAux.thetaTot, sumUpTo_lvV_clb]

/-- The time slice of the layer stream function is that of `psiTot`. -/
private theorem layerPsi_slice_clb (P : AffineCore.DesignParams) (N1 : ℝ) (k : ℕ → ℕ)
    (S : AffineCore.SkeletonReadout)
    (m : ℕ) (C : LevelData) (L : LayerCoeffs) (Y : ℕ → LevelPair) (hN : L.N = C.S.N)
    (hσ : L.sigma = C.S.sigma) (t : ℝ) :
    AffineCore.Fields.psiOfLevels P N1 k S m (PsiLv L Y) t
      = fun y ↦ CascadeLemmaIAux.psiTot C L.kinv Y (AffineCore.N P N1 m) (S.zeta m) (S.Minv m)
          (AffineCore.J k m) (t, y) := by
  funext y
  simp only [AffineCore.Fields.psiOfLevels, CascadeLemmaIAux.psiTot, sumUpTo_psiLv_clb C L Y hN hσ]

/-- The layer stream function is `psiTot`. -/
private theorem layerPsi_clb (P : AffineCore.DesignParams) (N1 : ℝ) (k : ℕ → ℕ)
    (S : AffineCore.SkeletonReadout)
    (m : ℕ) (C : LevelData) (L : LayerCoeffs) (Y : ℕ → LevelPair) (hN : L.N = C.S.N)
    (hσ : L.sigma = C.S.sigma) (t : ℝ) (x : R2) :
    layerPsi P N1 k S m L Y t x
      = CascadeLemmaIAux.psiTot C L.kinv Y (AffineCore.N P N1 m) (S.zeta m) (S.Minv m)
        (AffineCore.J k m)
          (t, x) := by
  change AffineCore.Fields.psiOfLevels P N1 k S m (PsiLv L Y) t x = _
  rw [layerPsi_slice_clb P N1 k S m C L Y hN hσ]

/-- The layer vorticity at time `t` is the Laplacian of the slice of `psiTot`. -/
private theorem layerOmega_slice_clb (P : AffineCore.DesignParams) (N1 : ℝ) (k : ℕ → ℕ)
    (S : AffineCore.SkeletonReadout)
    (m : ℕ) (C : LevelData) (L : LayerCoeffs) (Y : ℕ → LevelPair) (hN : L.N = C.S.N)
    (hσ : L.sigma = C.S.sigma) (t : ℝ) :
    layerOmega P N1 k S m L Y t
      = fun x ↦ Laplacian.laplacian (fun y ↦
        CascadeLemmaIAux.psiTot C L.kinv Y (AffineCore.N P N1 m)
          (S.zeta m) (S.Minv m) (AffineCore.J k m) (t, y)) x := by
  funext x
  change Laplacian.laplacian (AffineCore.Fields.psiOfLevels P N1 k S m (PsiLv L Y) t) x = _
  rw [layerPsi_slice_clb P N1 k S m C L Y hN hσ]

/-- The parity part of part (i) of the cascade lemma, for a family that satisfies the level
invariants and parities of framework level data. -/
private theorem par_of_clb (P : AffineCore.DesignParams) (N1 : ℝ) (k : ℕ → ℕ)
    (S : AffineCore.SkeletonReadout)
    (m : ℕ) (C : LevelData) (L : LayerCoeffs) (Y : ℕ → LevelPair) (hN : L.N = C.S.N)
    (hσ : L.sigma = C.S.sigma) (hT : S.Tstar = C.S.Tstar)
    (hOK : ∀ n, n ≤ AffineCore.J k m → C.LevelOK Y n)
    (hP : ∀ n, n ≤ AffineCore.J k m → LevelData.ParityOK Y n)
    (hJ : 2 * AffineCore.J k m + 1 ≤ C.rstar)
    {kap : ℝ} (hk : TMem C.D (fun _ ↦ 1) kap 0 L.kinv) (hkap : 0 ≤ kap)
    {zeta : ℝ → R2} {Minv : ℝ → (R2 →L[ℝ] R2)}
    (hz : ContDiffOn ℝ ∞ zeta C.D.cdom) (hM : ContDiffOn ℝ ∞ Minv C.D.cdom)
    (hzI : ∀ t ∈ C.D.I, S.zeta m t = zeta t) (hMI : ∀ t ∈ C.D.I, S.Minv m t = Minv t) :
    cascadeLemma_i_par P N1 k S m L Y := by
  have eψ : ∀ t, t < C.S.Tstar → (fun y ↦ CascadeLemmaIAux.psiTot C L.kinv Y (AffineCore.N P N1 m)
      (S.zeta m) (S.Minv m) (AffineCore.J k m) (t, y)) = fun y ↦ CascadeLemmaIAux.psiTot C L.kinv Y
        (AffineCore.N P N1 m) zeta Minv (AffineCore.J k m) (t, y) :=
    fun t ht ↦ funext fun y ↦ CascadeLemmaIAux.psiTot_congr_cli C hOK hk hkap hJ _ hzI hMI (t, y) ht
  refine ⟨fun t _ x ↦ ?_, fun t _ x ↦ ?_, fun t ht x ↦ ?_⟩
  · rw [layerTheta_clb, layerTheta_clb]
    exact CascadeLemmaIAux.thetaTot_odd hP _ _ _ t x
  · rw [layerPsi_clb P N1 k S m C L Y hN hσ, layerPsi_clb P N1 k S m C L Y hN hσ]
    exact CascadeLemmaIAux.psiTot_even C hP _ _ _ _ t x
  · have ht' : t < C.S.Tstar := by rw [← hT]; exact ht.2
    have e := layerOmega_slice_clb P N1 k S m C L Y hN hσ t
    rw [eψ t ht'] at e
    rw [e]
    exact CascadeLemmaIAux.omegaTot_even_laplacian C hOK hP hk hkap hJ hz hM ht' x

/-- The regularity part of part (i) of the cascade lemma, for a family that satisfies the level
invariants of framework level data, with smooth covector and inverse flow map agreeing with the
readout on the window. -/
private theorem reg_of_clb (P : AffineCore.DesignParams) (N1 : ℝ) (k : ℕ → ℕ)
    (S : AffineCore.SkeletonReadout)
    (m : ℕ) (C : LevelData) (L : LayerCoeffs) (Y : ℕ → LevelPair) (hN : L.N = C.S.N)
    (hσ : L.sigma = C.S.sigma) (hT : S.Tstar = C.S.Tstar) (htin : S.tIn m = C.S.tin)
    (hell : AffineCore.ell P N1 m = C.S.ell) (hOK : ∀ n, n ≤ AffineCore.J k m → C.LevelOK Y n)
    (hJ : 2 * AffineCore.J k m + 1 ≤ C.rstar) {kap : ℝ} (hk : TMem C.D (fun _ ↦ 1) kap 0 L.kinv)
    (hkap : 0 ≤ kap) {zeta : ℝ → R2} {Minv : ℝ → (R2 →L[ℝ] R2)}
    (hz : ContDiffOn ℝ ∞ zeta C.D.cdom) (hM : ContDiffOn ℝ ∞ Minv C.D.cdom)
    (hzI : ∀ t ∈ C.D.I, S.zeta m t = zeta t) (hMI : ∀ t ∈ C.D.I, S.Minv m t = Minv t) :
    cascadeLemma_i_reg P N1 k S m L Y := by
  have hsub : Ico 0 S.Tstar ×ˢ (univ : Set R2) ⊆ Iio C.S.Tstar ×ˢ (univ : Set R2) :=
    prod_mono (fun t ht ↦ by rw [← hT]; exact ht.2) subset_rfl
  have eθ : ∀ z ∈ Ico 0 S.Tstar ×ˢ (univ : Set R2),
      (fun z : ℝ × R2 ↦ layerTheta P N1 k S m Y z.1 z.2) z
      = CascadeLemmaIAux.thetaTot Y (AffineCore.N P N1 m) zeta Minv (AffineCore.J k m) z := by
    intro z hz'
    change layerTheta P N1 k S m Y z.1 z.2 = _
    rw [layerTheta_clb]
    exact CascadeLemmaIAux.thetaTot_congr_cli C hOK hJ _ hzI hMI z (hsub hz').1
  have eψ : ∀ z ∈ Ico 0 S.Tstar ×ˢ (univ : Set R2),
      (fun z : ℝ × R2 ↦ layerPsi P N1 k S m L Y z.1 z.2) z
      = CascadeLemmaIAux.psiTot C L.kinv Y (AffineCore.N P N1 m) zeta Minv
        (AffineCore.J k m) z := by
    intro z hz'
    change layerPsi P N1 k S m L Y z.1 z.2 = _
    rw [layerPsi_clb P N1 k S m C L Y hN hσ]
    exact CascadeLemmaIAux.psiTot_congr_cli C hOK hk hkap hJ _ hzI hMI z (hsub hz').1
  refine ⟨?_, ?_, fun t ht x ↦ ⟨?_, ?_⟩, fun t _ x hx ↦ ⟨?_, ?_⟩⟩
  · exact ((CascadeLemmaIAux.thetaTot_smooth C hOK hJ hz hM).mono hsub).congr eθ
  · exact ((CascadeLemmaIAux.psiTot_smooth C hOK hk hkap hJ hz hM).mono hsub).congr eψ
  · rw [layerTheta_clb]
    exact CascadeLemmaIAux.thetaTot_vanish C hOK hJ _ _ _ t (by rw [← htin]; exact ht) x
  · rw [layerPsi_clb P N1 k S m C L Y hN hσ]
    exact CascadeLemmaIAux.psiTot_vanish C hOK hk hkap hJ _ _ _ t (by rw [← htin]; exact ht) x
  · rw [layerTheta_clb]
    refine CascadeLemmaIAux.thetaTot_support C hOK hJ _ _ _ t x ?_
    rw [← hell]; exact not_le.1 hx
  · rw [layerPsi_clb P N1 k S m C L Y hN hσ]
    refine CascadeLemmaIAux.psiTot_support C hOK hk hkap hJ _ _ _ t x ?_
    rw [← hell]; exact not_le.1 hx

/-- The mean part of part (i) of the cascade lemma: the layer vorticity is integrable with integral
zero at every time. -/
private theorem mean_of_clb (P : AffineCore.DesignParams) (N1 : ℝ) (k : ℕ → ℕ)
    (S : AffineCore.SkeletonReadout)
    (m : ℕ) (C : LevelData) (L : LayerCoeffs) (Y : ℕ → LevelPair) (hN : L.N = C.S.N)
    (hσ : L.sigma = C.S.sigma) (hT : S.Tstar = C.S.Tstar)
    (hOK : ∀ n, n ≤ AffineCore.J k m → C.LevelOK Y n)
    (hJ : 2 * AffineCore.J k m + 1 ≤ C.rstar) {kap : ℝ} (hk : TMem C.D (fun _ ↦ 1) kap 0 L.kinv)
    (hkap : 0 ≤ kap) {zeta : ℝ → R2} {Minv : ℝ → (R2 →L[ℝ] R2)}
    (hz : ContDiffOn ℝ ∞ zeta C.D.cdom) (hM : ContDiffOn ℝ ∞ Minv C.D.cdom)
    (hzI : ∀ t ∈ C.D.I, S.zeta m t = zeta t) (hMI : ∀ t ∈ C.D.I, S.Minv m t = Minv t)
    (M : ℝ → (R2 →L[ℝ] R2)) (hMM : ∀ t ∈ C.D.I, ∀ a, M t (Minv t a) = a) :
    cascadeLemma_i_mean P N1 k S m L Y := by
  intro t ht
  have ht' : t < C.S.Tstar := by rw [← hT]; exact ht.2
  have e := layerOmega_slice_clb P N1 k S m C L Y hN hσ t
  have eψ : (fun y ↦ CascadeLemmaIAux.psiTot C L.kinv Y (AffineCore.N P N1 m) (S.zeta m) (S.Minv m)
      (AffineCore.J k m) (t, y)) = fun y ↦
        CascadeLemmaIAux.psiTot C L.kinv Y (AffineCore.N P N1 m) zeta
        Minv (AffineCore.J k m) (t, y) :=
    funext fun y ↦ CascadeLemmaIAux.psiTot_congr_cli C hOK hk hkap hJ _ hzI hMI (t, y) ht'
  rw [eψ] at e
  rw [e]
  exact ⟨CascadeLemmaIAux.integrable_omegaTot_laplacian C hOK hk hkap hJ hz hM M hMM ht',
    CascadeLemmaIAux.integral_omegaTot_laplacian_eq_zero C hOK hk hkap hJ hz hM M hMM ht'⟩

section OfLayer

open AffineCore.Construction.Cascade.LevelsOfLayerAux

/-- The parity part of part (i) under the layer hypotheses, for a family starting at `V0of`, `W0of`
and solving its forced systems. -/
theorem par_of_layer {W : AffineCore.LemmaSWindows} {P : AffineCore.DesignParams}
    {B : AffineCore.ProfileBounds} {ε N1 : ℝ}
    {k : ℕ → ℕ} {S : AffineCore.SkeletonReadout} {m : ℕ} {Cb Cprime cj : ℕ → ℝ}
    {Sc : AffineCore.CascadeClasses.Scales} {L : LayerCoeffs} {Minv : ℝ → Mat2} {ah bh : ℝ → ℝ}
    (h52f : AffineCore.Cascade.ClassAlgebraStatement) (CRc : ℕ → ℝ)
    (H : LayerHyps W P B ε N1 k S m Cb Cprime cj Sc L Minv ah bh)
    {Y : ℕ → LevelPair} (h0 : Y 0 = (V0of P N1 k S m Sc, W0of P N1 k S m Sc))
    (hsol : ∀ n, 1 ≤ n → n ≤ AffineCore.J k m →
      AffineCore.Cascade.SolvesForced Sc.toFrame ah bh (AffineCore.Cascade.fPair L Y n)
        (AffineCore.Cascade.yPair Y n))
    (hMs : ContDiffOn ℝ ∞ Minv Sc.toFrame.cdom) {zeta : ℝ → R2}
    (hzs : ContDiffOn ℝ ∞ zeta Sc.toFrame.cdom) (hzI : ∀ t ∈ Sc.toFrame.I, S.zeta m t = zeta t) :
    cascadeLemma_i_par P N1 k S m L Y := by
  have hJ2 : 2 * AffineCore.J k m ≤ AffineCore.Cascade.rStar k m + 1 := by
    have := CascIOwnedGlueAux.casc_i_own_g_budget k m; omega
  have hOK := levelOK_of h52f CRc H hJ2 h0 hsol
  have hP := parityOK_of h52f CRc H hJ2 h0 hsol
  have hcm := coeffMem_of h52f CRc H
  have hSc := H.hSc
  refine par_of_clb P N1 k S m (dataOf CRc H) L Y ?_ ?_ ?_ hOK hP
      (CascIOwnedGlueAux.casc_i_own_g_budget k m)
    (hcm.fl_kinv 0 (Nat.zero_le _)) (hcm.fl_kap 0) hzs hMs hzI (fun t ht ↦ (H.hMinv t ht).symm)
  · change L.N = Sc.N
    rw [H.hN, hSc.2.1]
  · change L.sigma = Sc.sigma
    rw [H.hsig, hSc.2.2.1]
  · change S.Tstar = Sc.Tstar
    exact hSc.1.2.2.1.symm

/-- The regularity part of part (i) under the layer hypotheses. -/
theorem reg_of_layer {W : AffineCore.LemmaSWindows} {P : AffineCore.DesignParams}
    {B : AffineCore.ProfileBounds} {ε N1 : ℝ}
    {k : ℕ → ℕ} {S : AffineCore.SkeletonReadout} {m : ℕ} {Cb Cprime cj : ℕ → ℝ}
    {Sc : AffineCore.CascadeClasses.Scales} {L : LayerCoeffs} {Minv : ℝ → Mat2} {ah bh : ℝ → ℝ}
    (h52f : AffineCore.Cascade.ClassAlgebraStatement) (CRc : ℕ → ℝ)
    (H : LayerHyps W P B ε N1 k S m Cb Cprime cj Sc L Minv ah bh)
    {Y : ℕ → LevelPair} (h0 : Y 0 = (V0of P N1 k S m Sc, W0of P N1 k S m Sc))
    (hsol : ∀ n, 1 ≤ n → n ≤ AffineCore.J k m →
      AffineCore.Cascade.SolvesForced Sc.toFrame ah bh (AffineCore.Cascade.fPair L Y n)
        (AffineCore.Cascade.yPair Y n))
    (hMs : ContDiffOn ℝ ∞ Minv Sc.toFrame.cdom) {zeta : ℝ → R2}
    (hzs : ContDiffOn ℝ ∞ zeta Sc.toFrame.cdom) (hzI : ∀ t ∈ Sc.toFrame.I, S.zeta m t = zeta t) :
    cascadeLemma_i_reg P N1 k S m L Y := by
  have hJ2 : 2 * AffineCore.J k m ≤ AffineCore.Cascade.rStar k m + 1 := by
    have := CascIOwnedGlueAux.casc_i_own_g_budget k m; omega
  have hOK := levelOK_of h52f CRc H hJ2 h0 hsol
  have hcm := coeffMem_of h52f CRc H
  have hSc := H.hSc
  refine reg_of_clb P N1 k S m (dataOf CRc H) L Y ?_ ?_ ?_ ?_ ?_ hOK
      (CascIOwnedGlueAux.casc_i_own_g_budget k m)
    (hcm.fl_kinv 0 (Nat.zero_le _)) (hcm.fl_kap 0) hzs hMs hzI (fun t ht ↦ (H.hMinv t ht).symm)
  · change L.N = Sc.N
    rw [H.hN, hSc.2.1]
  · change L.sigma = Sc.sigma
    rw [H.hsig, hSc.2.2.1]
  · change S.Tstar = Sc.Tstar
    exact hSc.1.2.2.1.symm
  · change S.tIn m = Sc.tin
    exact hSc.1.2.1.symm
  · change AffineCore.ell P N1 m = Sc.ell
    exact hSc.1.2.2.2.1.symm

/-- The mean part of part (i) under the layer hypotheses. -/
theorem mean_of_layer {W : AffineCore.LemmaSWindows} {P : AffineCore.DesignParams}
    {B : AffineCore.ProfileBounds} {ε N1 : ℝ}
    {k : ℕ → ℕ} {S : AffineCore.SkeletonReadout} {m : ℕ} {Cb Cprime cj : ℕ → ℝ}
    {Sc : AffineCore.CascadeClasses.Scales} {L : LayerCoeffs} {Minv : ℝ → Mat2} {ah bh : ℝ → ℝ}
    (h52f : AffineCore.Cascade.ClassAlgebraStatement) (CRc : ℕ → ℝ)
    (H : LayerHyps W P B ε N1 k S m Cb Cprime cj Sc L Minv ah bh)
    {Y : ℕ → LevelPair} (h0 : Y 0 = (V0of P N1 k S m Sc, W0of P N1 k S m Sc))
    (hsol : ∀ n, 1 ≤ n → n ≤ AffineCore.J k m →
      AffineCore.Cascade.SolvesForced Sc.toFrame ah bh (AffineCore.Cascade.fPair L Y n)
        (AffineCore.Cascade.yPair Y n))
    (hMs : ContDiffOn ℝ ∞ Minv Sc.toFrame.cdom) {zeta : ℝ → R2}
    (hzs : ContDiffOn ℝ ∞ zeta Sc.toFrame.cdom) (hzI : ∀ t ∈ Sc.toFrame.I, S.zeta m t = zeta t)
    (hinv : ∀ t ∈ Sc.toFrame.I, TwoScale.IsTwoSidedInv (S.M m t) (S.Minv m t)) :
    cascadeLemma_i_mean P N1 k S m L Y := by
  have hMM : ∀ t ∈ Sc.toFrame.I, ∀ a, S.M m t (Minv t a) = a := by
    intro t ht a
    rw [H.hMinv t ht]
    have h2 := (hinv t ht).2
    have := congrArg (fun T : Mat2 ↦ T a) h2
    simpa using this
  have hJ2 : 2 * AffineCore.J k m ≤ AffineCore.Cascade.rStar k m + 1 := by
    have := CascIOwnedGlueAux.casc_i_own_g_budget k m; omega
  have hOK := levelOK_of h52f CRc H hJ2 h0 hsol
  have hcm := coeffMem_of h52f CRc H
  have hSc := H.hSc
  refine mean_of_clb P N1 k S m (dataOf CRc H) L Y ?_ ?_ ?_ hOK
      (CascIOwnedGlueAux.casc_i_own_g_budget k m)
    (hcm.fl_kinv 0 (Nat.zero_le _)) (hcm.fl_kap 0) hzs hMs hzI
      (fun t ht ↦ (H.hMinv t ht).symm) (S.M m) hMM
  · change L.N = Sc.N
    rw [H.hN, hSc.2.1]
  · change L.sigma = Sc.sigma
    rw [H.hsig, hSc.2.2.1]
  · change S.Tstar = Sc.Tstar
    exact hSc.1.2.2.1.symm

end OfLayer

end AffineCore.Construction.Cascade.CascadeLemmaIBridgeAux
