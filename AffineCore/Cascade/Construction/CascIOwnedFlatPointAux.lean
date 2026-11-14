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
import AffineCore.Cascade.Construction.LevelSettingFacets
import AffineCore.Cascade.Construction.CascIOwnedVanishAux
import AffineCore.Cascade.Construction.CascIOwnedFlatPackAux

/-!
# The owned forces at flat points

The owned-force part of the cascade lemma asks that the layer forces be the residuals of background
plus layer minus those of the background. At the planting time on the core and on the boundary
`|x| = K ℓ` of the core ball, the summed levels are flat at the lifted point, so both sides reduce
to the same expression: `casc_i_own_c_layer` and its forms prove the identity there for the
temperature force and the vorticity residual, using Lemma 2.3 (I3) for the Laplacian.
-/

public section

noncomputable section
open Real Set
open scoped ContDiff Topology

namespace AffineCore.Construction.Cascade.CascIOwnedFlatPointAux

open BoussinesqBlowup AffineCore.Cascade AffineCore.Construction.Cascade.CascIOwnedVanishAux
  AffineCore.Construction.Cascade.CascIOwnedFlatPackAux

/-- Given Lemma 2.3 (I3), at a time `t` with `t = tIn` and `|x| ≤ K ℓ`, or `t > tIn` and
`|x| = K ℓ`, where the summed levels have zero first and the stream function zero second derivatives
at the lifted point, the temperature force and vorticity residual of the layer are the owned
residuals. -/
private theorem casc_i_own_c_layer (hI3 : TwoScale.LaplacianLiftStatement)
    {W : LemmaSWindows} {Lc : CascadeLetters} {P : DesignParams} {B : ProfileBounds} {ε N1 : ℝ}
    {k : ℕ → ℕ} {S : SkeletonReadout} {m : ℕ} {Cb Cprime cj CRc : ℕ → ℝ} {K : ℝ}
    {Kmaster : ℕ → ℝ} {Θb Ψb : ℝ → R2 → ℝ} {L : LayerCoeffs} {Minv : ℝ → Mat2} {ah bh : ℝ → ℝ}
    {Sc : CascadeClasses.Scales} {Y : ℕ → LevelPair}
    (hbase : CascadeHypBase W Lc P B ε N1 k S m Cb Cprime cj CRc K Kmaster)
    (haff : CascadeHypH6Affine P N1 k S m K Θb Ψb)
    (hset : LevelSetting Sc.toFrame L (S.M m) Minv (S.zeta m) (S.Gbelow P N1 k m) (S.ramp P N1 k m)
      (S.Theta m) (S.OmegaHat P N1 m) (fun t ↦ S.ramp P N1 k m t * S.Theta m t)
      (fun t ↦ S.ramp P N1 k m t * S.OmegaHat P N1 m t) P.F P.fBump ah bh (J k m) Y)
    (hpins : LayerPins P N1 k S m L Minv ah bh)
    (ht0 : Sc.t0 = 0) (htin : Sc.tin = S.tIn m) (hTs : Sc.Tstar = S.Tstar)
    (hΨs : ContDiffOn ℝ ∞ (Fields.sumUpTo (J k m) (PsiLv L Y))
      {z : ℝ × ℝ × R2 | 0 < z.1 ∧ z.1 < S.Tstar})
    (hearly : ∀ z : ℝ × ℝ × R2, z.1 ≤ S.tIn m →
      Fields.sumUpTo (J k m) (lvV Y) z = 0 ∧ Fields.sumUpTo (J k m) (PsiLv L Y) z = 0)
    {t : ℝ} {x : R2} (ht : t ∈ Ico 0 S.Tstar)
    (hc : (t = S.tIn m ∧ ‖x‖ ≤ K * ell P N1 m) ∨ (S.tIn m < t ∧ ‖x‖ = K * ell P N1 m))
    (hflatV : HasFDerivAt (Fields.sumUpTo (J k m) (lvV Y)) (0 : ℝ × ℝ × R2 →L[ℝ] ℝ)
      (t, N P N1 m * inner ℝ (S.zeta m t) x, S.Minv m t x))
    (hflatP : HasFDerivAt (Fields.sumUpTo (J k m) (PsiLv L Y)) (0 : ℝ × ℝ × R2 →L[ℝ] ℝ)
      (t, N P N1 m * inner ℝ (S.zeta m t) x, S.Minv m t x))
    (hflat2 : ∀ u u' : ℝ × ℝ × R2,
      CascadeClasses.dd u (CascadeClasses.dd u' (Fields.sumUpTo (J k m) (PsiLv L Y)))
          (t, N P N1 m * inner ℝ (S.zeta m t) x, S.Minv m t x) = 0 ∧
        HasFDerivAt (CascadeClasses.dd u
          (CascadeClasses.dd u' (Fields.sumUpTo (J k m) (PsiLv L Y))))
          (0 : ℝ × ℝ × R2 →L[ℝ] ℝ) (t, N P N1 m * inner ℝ (S.zeta m t) x, S.Minv m t x))
    (hΔfd : fderiv ℝ (fun q : ℝ × ℝ × R2 ↦
        TwoScale.DeltaNMAt (N P N1 m) (S.Minv m q.1) (S.p m) (Fields.sumUpTo (J k m) (PsiLv L Y)) q)
      (t, N P N1 m * inner ℝ (S.zeta m t) x, S.Minv m t x) = 0) :
    CascadeClasses.natural (N P N1 m) (S.zeta m) (S.Minv m)
        (Planar.Etheta (N P N1 m) (S.M m) (S.Minv m) (S.p m) (S.Gbelow P N1 k m)
          (Fields.sumUpTo (J k m) (lvV Y)) (Fields.sumUpTo (J k m) (PsiLv L Y))) (t, x)
      = Planar.ownedTheta Θb Ψb
          (fun τ y ↦ CascadeClasses.natural (N P N1 m) (S.zeta m) (S.Minv m)
            (Fields.sumUpTo (J k m) (lvV Y)) (τ, y))
          (fun τ y ↦ CascadeClasses.natural (N P N1 m) (S.zeta m) (S.Minv m)
            (Fields.sumUpTo (J k m) (PsiLv L Y)) (τ, y)) t x ∧
    CascadeClasses.natural (N P N1 m) (S.zeta m) (S.Minv m)
        (Planar.Eomega (N P N1 m) (S.Minv m) (S.p m)
          (Fields.sumUpTo (J k m) (lvV Y)) (Fields.sumUpTo (J k m) (PsiLv L Y))) (t, x)
      = Planar.ownedOmega Θb Ψb
          (fun τ y ↦ CascadeClasses.natural (N P N1 m) (S.zeta m) (S.Minv m)
            (Fields.sumUpTo (J k m) (lvV Y)) (τ, y))
          (fun τ y ↦ CascadeClasses.natural (N P N1 m) (S.zeta m) (S.Minv m)
            (Fields.sumUpTo (J k m) (PsiLv L Y)) (τ, y)) t x := by
  have htI : t ∈ Ico (S.tIn m) S.Tstar := by
    rcases hc with ⟨h, -⟩ | ⟨h, -⟩
    · exact ⟨h.symm.le, ht.2⟩
    · exact ⟨h.le, ht.2⟩
  have hxK : ‖x‖ ≤ K * ell P N1 m := by
    rcases hc with ⟨-, h⟩ | ⟨-, h⟩
    · exact h
    · exact h.le
  have htin0 : 0 < S.tIn m := hbase.tIn_pos
  have htc : t ∈ Ioo 0 S.Tstar := ⟨htin0.trans_le htI.1, ht.2⟩
  have hzeta : ∀ τ ∈ Ico (S.tIn m) S.Tstar, S.zeta m τ = TwoScale.covec (S.Minv m τ) (S.p m) :=
    fun τ hτ ↦ hbase.zeta_eq hτ
  have hinv : ∀ τ ∈ Ico (S.tIn m) S.Tstar, TwoScale.IsTwoSidedInv (S.M m τ) (S.Minv m τ) :=
    fun τ hτ ↦ hbase.inv hτ
  have hdet : ∀ τ ∈ Ico (S.tIn m) S.Tstar, Mat2.det (S.M m τ) = 1 := fun τ hτ ↦ hbase.det hτ
  have hζ : DifferentiableWithinAt ℝ (S.zeta m) (Ico (S.tIn m) S.Tstar) t :=
    (hbase.smooth_zeta.1.differentiableOn (by simp)) t htI
  have hMi : DifferentiableWithinAt ℝ (S.Minv m) (Ico (S.tIn m) S.Tstar) t :=
    (hbase.smooth_frameMinv.1.differentiableOn (by simp)) t htI
  have hdata := hset.data
  have hcdom : Sc.toFrame.cdom = Ioo 0 S.Tstar := by
    change Ioo Sc.t0 Sc.Tstar = _; rw [ht0, hTs]
  have hIeq : ∀ {τ : ℝ}, τ ∈ Ico (S.tIn m) S.Tstar → τ ∈ Sc.toFrame.I := by
    intro τ hτ; change τ ∈ Ico Sc.tin Sc.Tstar; rw [htin, hTs]; exact hτ
  have hnhd : Sc.toFrame.cdom ∈ 𝓝 t := by rw [hcdom]; exact isOpen_Ioo.mem_nhds htc
  have hkapd : DifferentiableWithinAt ℝ L.kap (Ico (S.tIn m) S.Tstar) t :=
    ((hdata.kap_smooth.differentiableOn (by simp)).differentiableAt hnhd).differentiableWithinAt
  have hcpd : ∀ i, DifferentiableWithinAt ℝ (L.cp i) (Ico (S.tIn m) S.Tstar) t := fun i ↦
    (((hdata.coeffs_smooth i).1.differentiableOn (by simp)).differentiableAt hnhd)
      |>.differentiableWithinAt
  have hCmd : ∀ i l, DifferentiableWithinAt ℝ (L.Cm i l) (Ico (S.tIn m) S.Tstar) t := fun i l ↦
    ((((hdata.coeffs_smooth i).2.2.2 l).differentiableOn (by simp)).differentiableAt hnhd)
      |>.differentiableWithinAt
  have hp : L.p = S.p m := hpins.2.2.1
  have hMpin : ∀ τ ∈ Ico (S.tIn m) S.Tstar, Minv τ = S.Minv m τ := fun τ hτ ↦ (hpins.2.2.2 τ hτ).1
  have hkap : ∀ τ ∈ Ico (S.tIn m) S.Tstar,
      TwoScale.kappaOf (S.Minv m τ) (S.p m) = L.kap τ := by
    intro τ hτ
    rw [TwoScale.kappaOf, ← hzeta τ hτ, hdata.kap_eq (hIeq hτ)]
  have hcp : ∀ τ ∈ Ico (S.tIn m) S.Tstar, ∀ i,
      (TwoScale.metricC (S.Minv m τ) (S.p m)) i = L.cp i τ := by
    intro τ hτ i
    rw [(hdata.coeffs_eq (hIeq hτ) i).1, hMpin τ hτ, hp]
  have hCm : ∀ τ ∈ Ico (S.tIn m) S.Tstar, ∀ i l,
      (TwoScale.metricC (S.Minv m τ) (e l)) i = L.Cm i l τ := by
    intro τ hτ i l
    rw [(hdata.coeffs_eq (hIeq hτ) i).2.2.2 l, hMpin τ hτ]
  have hreg : ∀ τ ∈ Ico (S.tIn m) S.Tstar, ∃ O : Set R2, IsOpen O ∧ x ∈ O ∧
      ContDiffOn ℝ 3 (Ψb τ) O := by
    intro τ hτ
    obtain ⟨O, hO, hsub, hC3, -, -⟩ := haff τ hτ
    exact ⟨O, hO, hsub (mem_closedBall_zero_iff.mpr hxK), hC3⟩
  exact ⟨casc_i_own_c_theta (N P N1 m) (S.zeta m) (S.Minv m) (S.M m) (S.p m) (S.Gbelow P N1 k m)
      Θb Ψb _ _ htI (fun z hz ↦ (hearly z hz).1) hζ hMi hflatV hflatP,
    casc_i_own_c_omega hI3 (N P N1 m) (S.zeta m) (S.Minv m) (S.M m) (S.p m) Θb Ψb _ _
      L.kap L.cp L.Cm htin0 htI hΨs (fun z hz ↦ (hearly z hz).2) hzeta hinv hdet hζ hMi hkapd
      hcpd hCmd hkap hcp hCm hreg hflatV hflatP hflat2 hΔfd⟩

/-- The same identity with the flatness hypotheses stated for the layer fields. -/
private theorem casc_i_own_c_layer_fields (hI3 : TwoScale.LaplacianLiftStatement)
    {W : LemmaSWindows} {Lc : CascadeLetters} {P : DesignParams} {B : ProfileBounds} {ε N1 : ℝ}
    {k : ℕ → ℕ} {S : SkeletonReadout} {m : ℕ} {Cb Cprime cj CRc : ℕ → ℝ} {K : ℝ}
    {Kmaster : ℕ → ℝ} {Θb Ψb : ℝ → R2 → ℝ} {L : LayerCoeffs} {Minv : ℝ → Mat2} {ah bh : ℝ → ℝ}
    {Sc : CascadeClasses.Scales} {Y : ℕ → LevelPair}
    (hbase : CascadeHypBase W Lc P B ε N1 k S m Cb Cprime cj CRc K Kmaster)
    (haff : CascadeHypH6Affine P N1 k S m K Θb Ψb)
    (hset : LevelSetting Sc.toFrame L (S.M m) Minv (S.zeta m) (S.Gbelow P N1 k m) (S.ramp P N1 k m)
      (S.Theta m) (S.OmegaHat P N1 m) (fun t ↦ S.ramp P N1 k m t * S.Theta m t)
      (fun t ↦ S.ramp P N1 k m t * S.OmegaHat P N1 m t) P.F P.fBump ah bh (J k m) Y)
    (hpins : LayerPins P N1 k S m L Minv ah bh)
    (ht0 : Sc.t0 = 0) (htin : Sc.tin = S.tIn m) (hTs : Sc.Tstar = S.Tstar)
    (hΨs : ContDiffOn ℝ ∞ (Fields.sumUpTo (J k m) (PsiLv L Y))
      {z : ℝ × ℝ × R2 | 0 < z.1 ∧ z.1 < S.Tstar})
    (hearly : ∀ z : ℝ × ℝ × R2, z.1 ≤ S.tIn m →
      Fields.sumUpTo (J k m) (lvV Y) z = 0 ∧ Fields.sumUpTo (J k m) (PsiLv L Y) z = 0)
    {t : ℝ} {x : R2} (ht : t ∈ Ico 0 S.Tstar)
    (hc : (t = S.tIn m ∧ ‖x‖ ≤ K * ell P N1 m) ∨ (S.tIn m < t ∧ ‖x‖ = K * ell P N1 m))
    (hflatV : HasFDerivAt (Fields.sumUpTo (J k m) (lvV Y)) (0 : ℝ × ℝ × R2 →L[ℝ] ℝ)
      (t, N P N1 m * inner ℝ (S.zeta m t) x, S.Minv m t x))
    (hflatP : HasFDerivAt (Fields.sumUpTo (J k m) (PsiLv L Y)) (0 : ℝ × ℝ × R2 →L[ℝ] ℝ)
      (t, N P N1 m * inner ℝ (S.zeta m t) x, S.Minv m t x))
    (hflat2 : ∀ u u' : ℝ × ℝ × R2,
      CascadeClasses.dd u (CascadeClasses.dd u' (Fields.sumUpTo (J k m) (PsiLv L Y)))
          (t, N P N1 m * inner ℝ (S.zeta m t) x, S.Minv m t x) = 0 ∧
        HasFDerivAt (CascadeClasses.dd u
          (CascadeClasses.dd u' (Fields.sumUpTo (J k m) (PsiLv L Y))))
          (0 : ℝ × ℝ × R2 →L[ℝ] ℝ) (t, N P N1 m * inner ℝ (S.zeta m t) x, S.Minv m t x))
    (hΔfd : fderiv ℝ (fun q : ℝ × ℝ × R2 ↦
        TwoScale.DeltaNMAt (N P N1 m) (S.Minv m q.1) (S.p m) (Fields.sumUpTo (J k m) (PsiLv L Y)) q)
      (t, N P N1 m * inner ℝ (S.zeta m t) x, S.Minv m t x) = 0) :
    layerFTheta P N1 k S m L Y t x
      = Planar.ownedTheta Θb Ψb (layerTheta P N1 k S m Y) (layerPsi P N1 k S m L Y) t x ∧
    layerE P N1 k S m L Y t x
      = Planar.ownedOmega Θb Ψb (layerTheta P N1 k S m Y) (layerPsi P N1 k S m L Y) t x :=
  casc_i_own_c_layer hI3 hbase haff hset hpins ht0 htin hTs hΨs hearly ht hc hflatV hflatP hflat2
    hΔfd

/-- The same identity with the flatness derived from vanishing before planting and outside the tube.
-/
theorem casc_i_own_c_layer_closed (hI3 : TwoScale.LaplacianLiftStatement)
    {W : LemmaSWindows} {Lc : CascadeLetters} {P : DesignParams} {B : ProfileBounds} {ε N1 : ℝ}
    {k : ℕ → ℕ} {S : SkeletonReadout} {m : ℕ} {Cb Cprime cj CRc : ℕ → ℝ} {K : ℝ}
    {Kmaster : ℕ → ℝ} {Θb Ψb : ℝ → R2 → ℝ} {L : LayerCoeffs} {Minv : ℝ → Mat2} {ah bh : ℝ → ℝ}
    {Sc : CascadeClasses.Scales} {Y : ℕ → LevelPair}
    (hbase : CascadeHypBase W Lc P B ε N1 k S m Cb Cprime cj CRc K Kmaster)
    (haff : CascadeHypH6Affine P N1 k S m K Θb Ψb)
    (hset : LevelSetting Sc.toFrame L (S.M m) Minv (S.zeta m) (S.Gbelow P N1 k m) (S.ramp P N1 k m)
      (S.Theta m) (S.OmegaHat P N1 m) (fun t ↦ S.ramp P N1 k m t * S.Theta m t)
      (fun t ↦ S.ramp P N1 k m t * S.OmegaHat P N1 m t) P.F P.fBump ah bh (J k m) Y)
    (hpins : LayerPins P N1 k S m L Minv ah bh)
    (ht0 : Sc.t0 = 0) (htin : Sc.tin = S.tIn m) (hTs : Sc.Tstar = S.Tstar)
    (hVs : ContDiffOn ℝ ∞ (Fields.sumUpTo (J k m) (lvV Y))
      {z : ℝ × ℝ × R2 | 0 < z.1 ∧ z.1 < S.Tstar})
    (hΨs : ContDiffOn ℝ ∞ (Fields.sumUpTo (J k m) (PsiLv L Y))
      {z : ℝ × ℝ × R2 | 0 < z.1 ∧ z.1 < S.Tstar})
    (hearly : ∀ z : ℝ × ℝ × R2, z.1 ≤ S.tIn m →
      Fields.sumUpTo (J k m) (lvV Y) z = 0 ∧ Fields.sumUpTo (J k m) (PsiLv L Y) z = 0)
    (hout : ∀ z : ℝ × ℝ × R2, ell P N1 m < ‖z.2.2‖ →
      Fields.sumUpTo (J k m) (lvV Y) z = 0 ∧ Fields.sumUpTo (J k m) (PsiLv L Y) z = 0)
    {t : ℝ} {x : R2} (ht : t ∈ Ico 0 S.Tstar)
    (hc : (t = S.tIn m ∧ ‖x‖ ≤ K * ell P N1 m) ∨ (S.tIn m < t ∧ ‖x‖ = K * ell P N1 m)) :
    layerFTheta P N1 k S m L Y t x
      = Planar.ownedTheta Θb Ψb (layerTheta P N1 k S m Y) (layerPsi P N1 k S m L Y) t x ∧
    layerE P N1 k S m L Y t x
      = Planar.ownedOmega Θb Ψb (layerTheta P N1 k S m Y) (layerPsi P N1 k S m L Y) t x := by
  have htin0 : 0 < S.tIn m := hbase.tIn_pos
  have htinT : S.tIn m < S.Tstar := hbase.tIn_lt_Tstar
  have hell : 0 < ell P N1 m := hbase.ell_pos
  have hpack : HasFDerivAt (Fields.sumUpTo (J k m) (lvV Y)) (0 : ℝ × ℝ × R2 →L[ℝ] ℝ)
        (t, N P N1 m * inner ℝ (S.zeta m t) x, S.Minv m t x) ∧
      HasFDerivAt (Fields.sumUpTo (J k m) (PsiLv L Y)) (0 : ℝ × ℝ × R2 →L[ℝ] ℝ)
        (t, N P N1 m * inner ℝ (S.zeta m t) x, S.Minv m t x) ∧
      (∀ u u' : ℝ × ℝ × R2,
        CascadeClasses.dd u (CascadeClasses.dd u' (Fields.sumUpTo (J k m) (PsiLv L Y)))
            (t, N P N1 m * inner ℝ (S.zeta m t) x, S.Minv m t x) = 0 ∧
          HasFDerivAt (CascadeClasses.dd u
            (CascadeClasses.dd u' (Fields.sumUpTo (J k m) (PsiLv L Y))))
            (0 : ℝ × ℝ × R2 →L[ℝ] ℝ) (t, N P N1 m * inner ℝ (S.zeta m t) x, S.Minv m t x)) ∧
      fderiv ℝ (fun q : ℝ × ℝ × R2 ↦ TwoScale.DeltaNMAt (N P N1 m) (S.Minv m q.1) (S.p m)
          (Fields.sumUpTo (J k m) (PsiLv L Y)) q)
        (t, N P N1 m * inner ℝ (S.zeta m t) x, S.Minv m t x) = 0 := by
    rcases hc with ⟨hteq, -⟩ | ⟨htlt, hxeq⟩
    · subst hteq
      exact casc_i_own_p_flatpack_tIn (N P N1 m) (S.zeta m) (S.Minv m) (S.p m) _ _ x
        ⟨htin0, htinT⟩ hVs hΨs (fun q hq ↦ (hearly q hq).1) (fun q hq ↦ (hearly q hq).2)
    · have htI : t ∈ S.Iwin m := ⟨htlt.le, ht.2⟩
      have hMK : ‖S.M m t‖ ≤ K := ((hbase.h2.frame.frame_bound) t htI).1
      have hMinv : S.M m t (S.Minv m t x) = x := by
        have h := congrArg (fun Lm : Mat2 ↦ Lm x) (hbase.inv htI).2
        simpa using h
      have hzl : ell P N1 m ≤ ‖S.Minv m t x‖ := by
        have h1 : ‖x‖ ≤ ‖S.M m t‖ * ‖S.Minv m t x‖ := by
          conv_lhs => rw [← hMinv]
          exact ContinuousLinearMap.le_opNorm _ _
        have h2 : K * ell P N1 m ≤ K * ‖S.Minv m t x‖ := by
          rw [← hxeq]
          exact h1.trans (mul_le_mul_of_nonneg_right hMK (norm_nonneg _))
        have hK : 0 < K := by
          by_contra hK
          have hK' : K ≤ 0 := not_lt.mp hK
          have hM0 : S.M m t = 0 := by
            have : ‖S.M m t‖ ≤ 0 := hMK.trans hK'
            exact norm_le_zero_iff.mp this
          have h := congrArg (fun Lm : Mat2 ↦ Lm (e 0)) (hbase.inv htI).2
          simp only [hM0, ContinuousLinearMap.zero_comp, Fin.isValue,
              zero_apply, one_apply_eq_self] at h
          exact absurd (congrArg (fun v : R2 ↦ v 0) h) (by simp [e])
        exact le_of_mul_le_mul_left h2 hK
      exact casc_i_own_p_flatpack_outer (N P N1 m) (S.zeta m) (S.Minv m) (S.p m) _ _ x hell
        ⟨htin0.trans htlt, ht.2⟩ hVs hΨs (fun q hq ↦ (hout q hq).1) (fun q hq ↦ (hout q hq).2) hzl
  obtain ⟨hflatV, hflatP, hflat2, hΔfd⟩ := hpack
  exact casc_i_own_c_layer_fields hI3 hbase haff hset hpins ht0 htin hTs hΨs hearly ht hc hflatV
    hflatP hflat2 hΔfd

end AffineCore.Construction.Cascade.CascIOwnedFlatPointAux
