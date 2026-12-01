/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import Mathlib.Analysis.Calculus.LineDeriv.Basic

public import AffineCore.Cascade.Statement.Main
import AffineCore.Cascade.Construction.SeparatedProduct
import AffineCore.Cascade.Construction.ResidualLocality
import AffineCore.Cascade.Proofs.CascadeLemmaISupClosed
import AffineCore.Cascade.Proofs.LevelFlatness
import AffineCore.Skeleton.Proofs.TwoScale.LevelZeroShear
import CAS.CEGA

/-!
# Cascade lemma (ii): a layer is exactly linear on its core

Part (ii) of Lemma 5.3. During the window of stage `m`, on the flat core intersected with the cell,
the layer temperature is `ρ_m Θ_m N_m ⟪ζ_m, x⟫`, the layer velocity is the shear
`(ρ_m Ω_m ⟪ζ̂_m, x⟫) ζ̂_m^⊥` and the layer vorticity is the constant `ρ_m Ω_m`
(`cascadeLemma_ii_closed.proof`). The higher levels vanish there by Lemma 5.6 (B), and level zero is
linear by Lemma 2.4, with the stream profile the antiderivative `antiProfile F`, which is
`const + s²/2` where `F` is linear.
-/

public section

noncomputable section
open Real Set Filter
open scoped ContDiff Topology
open InnerProductSpace Laplacian

namespace AffineCore

namespace Cascade

open BoussinesqBlowup TwoScale CascadeClasses

namespace cascadeLemma_ii_closed.aux

open AffineCore.Construction.Cascade

/-- For a smooth, odd, `2π`-periodic profile `F`, the function `antiProfile F` has derivative `F`.
-/
private theorem c2ii_antiProfile_hasDerivAt {F : ℝ → ℝ} (hF : ContDiff ℝ ∞ F)
    (hodd : ∀ s, F (-s) = -F s) (hper : Function.Periodic F (2 * π)) (s : ℝ) :
    HasDerivAt (SeparatedProduct.antiProfile F) (F s) s := by
  have hΦs : ContDiff ℝ ∞ (SeparatedProduct.sepProd0 (fun _ ↦ (1 : ℝ)) F (fun _ ↦ (1 : ℝ))) := by
    have h1 : ContDiff ℝ ∞ (fun z : CascadeClasses.P3 ↦ z.2.1) :=
      contDiff_fst.comp contDiff_snd
    change ContDiff ℝ ∞ (fun z : CascadeClasses.P3 ↦ (1 : ℝ) * F z.2.1 * 1)
    exact (contDiff_const.mul (hF.comp h1)).mul contDiff_const
  have hΦp :
      CascadeClasses.SPeriodic (SeparatedProduct.sepProd0 (fun _ ↦ (1 : ℝ)) F (fun _ ↦ (1 : ℝ))) :=
    SeparatedProduct.sepProd0_periodic _ _ _ hper
  have hΦo : Framework.Cascade.HasParity Framework.Cascade.sNegL (-1)
      (SeparatedProduct.sepProd0 (fun _ ↦ (1 : ℝ)) F (fun _ ↦ (1 : ℝ))) :=
    SeparatedProduct.sepProd0_sParity _ _ _ hodd
  have hcyl : CascadeClasses.SCyl (univ : Set CascadeClasses.P3) := fun _ _ _ ↦ mem_univ _
  have hds : CascadeClasses.dd CascadeClasses.Ltr.s.vec
      (CascadeClasses.sAnti (SeparatedProduct.sepProd0 (fun _ ↦ (1 : ℝ)) F (fun _ ↦ (1 : ℝ))))
      ((0 : ℝ), s, (0 : BoussinesqBlowup.R2)) = F s := by
    rw [CascadeClasses.dd_s_sAnti isOpen_univ hcyl hΦs.contDiffOn hΦp (mem_univ _),
      CascadeClasses.Pne, Framework.Cascade.sOdd_smean_eq_zero hΦo hΦp, sub_zero]
    simp [SeparatedProduct.sepProd0]
  have hanti : CascadeClasses.sAnti
      (SeparatedProduct.sepProd0 (fun _ ↦ (1 : ℝ)) F (fun _ ↦ (1 : ℝ)))
      = fun z ↦ SeparatedProduct.antiProfile F z.2.1 := by
    funext z; rw [SeparatedProduct.sAnti_sepProd0]; simp [SeparatedProduct.sepProd0]
  have hsm := CascadeClasses.contDiffOn_sAnti isOpen_univ hcyl hΦs.contDiffOn
  have hd : DifferentiableAt ℝ
      (CascadeClasses.sAnti (SeparatedProduct.sepProd0 (fun _ ↦ (1 : ℝ)) F (fun _ ↦ (1 : ℝ))))
      ((0 : ℝ), s, (0 : BoussinesqBlowup.R2)) :=
    (hsm.contDiffAt univ_mem).differentiableAt (by simp)
  have hline := hd.hasFDerivAt.hasLineDerivAt CascadeClasses.Ltr.s.vec
  have hline' : HasDerivAt (fun u : ℝ ↦ SeparatedProduct.antiProfile F (s + u)) (F s) 0 := by
    have h1 : HasDerivAt (fun u : ℝ ↦
        CascadeClasses.sAnti (SeparatedProduct.sepProd0 (fun _ ↦ (1 : ℝ)) F (fun _ ↦ (1 : ℝ)))
          (((0 : ℝ), s, (0 : BoussinesqBlowup.R2)) + u • CascadeClasses.Ltr.s.vec))
        (F s) 0 := by
      have h2 : HasDerivAt (fun u : ℝ ↦
          CascadeClasses.sAnti (SeparatedProduct.sepProd0 (fun _ ↦ (1 : ℝ)) F (fun _ ↦ (1 : ℝ)))
            (((0 : ℝ), s, (0 : BoussinesqBlowup.R2)) + u • CascadeClasses.Ltr.s.vec))
          (fderiv ℝ (CascadeClasses.sAnti
            (SeparatedProduct.sepProd0 (fun _ ↦ (1 : ℝ)) F (fun _ ↦ (1 : ℝ))))
            ((0 : ℝ), s, (0 : BoussinesqBlowup.R2)) CascadeClasses.Ltr.s.vec) 0 := hline
      have hds' : fderiv ℝ (CascadeClasses.sAnti
            (SeparatedProduct.sepProd0 (fun _ ↦ (1 : ℝ)) F (fun _ ↦ (1 : ℝ))))
            ((0 : ℝ), s, (0 : BoussinesqBlowup.R2)) CascadeClasses.Ltr.s.vec = F s := hds
      rwa [hds'] at h2
    have h3 : (fun u : ℝ ↦
        CascadeClasses.sAnti (SeparatedProduct.sepProd0 (fun _ ↦ (1 : ℝ)) F (fun _ ↦ (1 : ℝ)))
          (((0 : ℝ), s, (0 : BoussinesqBlowup.R2)) + u • CascadeClasses.Ltr.s.vec))
        = fun u ↦ SeparatedProduct.antiProfile F (s + u) := by cas
    rwa [h3] at h1
  have h5 : HasDerivAt (fun y : ℝ ↦ SeparatedProduct.antiProfile F (s + (y + -s))) (F s) s :=
    HasDerivAt.comp_add_const s (-s) (by simpa using hline')
  have hfun : (fun y : ℝ ↦ SeparatedProduct.antiProfile F (s + (y + -s))) =
      SeparatedProduct.antiProfile F := by
    norm_num
  rwa [hfun] at h5

/-- Where `F s = s` for `|s| ≤ s₀`, the antiderivative is `antiProfile F 0 + s²/2` on `|s| ≤ s₀`. -/
private theorem c2ii_antiProfile_cell {F : ℝ → ℝ} (hF : ContDiff ℝ ∞ F) (hodd : ∀ s, F (-s) = -F s)
    (hper : Function.Periodic F (2 * π)) {s₀ : ℝ} (hlin : ∀ s, |s| ≤ s₀ → F s = s) (s : ℝ)
    (hs : |s| ≤ s₀) : SeparatedProduct.antiProfile F s = SeparatedProduct.antiProfile F 0 +
      s ^ 2 / 2 := by
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := s)
    (f := SeparatedProduct.antiProfile F) (f' := F)
    (fun u _ ↦ c2ii_antiProfile_hasDerivAt hF hodd hper u) (hF.continuous.intervalIntegrable 0 s)
  have hid : ∫ u in (0 : ℝ)..s, F u = ∫ u in (0 : ℝ)..s, u := by
    apply intervalIntegral.integral_congr
    intro u hu
    apply hlin
    rcases le_total 0 s with h | h
    · rw [uIcc_of_le h] at hu
      rw [abs_of_nonneg hu.1]
      exact hu.2.trans ((le_abs_self s).trans hs)
    · rw [uIcc_of_ge h] at hu
      rw [abs_of_nonpos hu.2]
      have : -s ≤ s₀ := (neg_le_abs s).trans hs
      linarith [hu.1]
  rw [hid, integral_id] at hftc
  linarith

/-- Exactness at one stage, by Lemma 2.4 (`LevelZeroShearStatement.proof`) and Lemma 5.6 (B)
(`LevelFlatnessStatement.proof`): an admissible design and the cascade hypotheses give the three
exact formulas of part (ii). -/
theorem c2ii_main {W : StageWindows} {Lc : CascadeLetters} {P : DesignParams} {B : ProfileBounds}
    {ε N1 : ℝ} {k : ℕ → ℕ} {S : SkeletonReadout} {m : ℕ} {Cb Cprime cj CRc : ℕ → ℝ} {K : ℝ}
    {Θb Ψb : ℝ → R2 → ℝ} {LC : LevelTableCoeffs} {rfrak : ℕ → ℝ} {L : LayerCoeffs}
    {Minv : ℝ → Mat2} {ah bh : ℝ → ℝ} {Sc : Scales} {Y : ℕ → LevelPair} (hadm : P.Admissible)
    (hyp :
      CascadeLemmaHyp W Lc P B ε N1 k S m Cb Cprime cj CRc K Θb Ψb LC rfrak L Minv ah bh Sc Y) :
    CascadeLemmaIi P N1 k S m L Y := by
  obtain ⟨hcasc, -, hLS, hpins, -, hset⟩ := hyp
  obtain ⟨⟨hH0H5, -, -, hsec2⟩, -⟩ := hcasc
  have hℓ : 0 < ell P N1 m := hH0H5.1.2.2.2.2.2.2.2.2.2.1
  obtain ⟨⟨-, htin, hT, hell, -, -⟩, -, -, -, -⟩ := hLS
  obtain ⟨hLN, hLσ, -, -⟩ := hpins
  have hflat := (LevelFlatnessStatement.proof _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hset).1
  obtain ⟨hdata, ⟨hV0, hW0, -⟩, -⟩ := hset
  obtain ⟨hN0, hσ0, -, -, -, -, -, -, -, -, -, -, -, -, hkkI, -, hI, -, -, -, -, -, hfpl, -⟩ :=
    hdata
  rw [hLN] at hN0
  rw [hLσ] at hσ0
  have htlt := Sc.toFrame.t0_lt_tin
  intro t ht x hxf hxc
  have htI : t ∈ Sc.toFrame.I := by
    change t ∈ Ico Sc.toFrame.tin Sc.toFrame.Tstar
    rw [htin, hT]; exact ht
  have hslab : ∀ (s : ℝ) (a : R2), ((t, s, a) : P3) ∈ Sc.toFrame.slab := fun s a ↦
    ⟨by change Sc.toFrame.t0 < t; rw [htin] at htlt; exact htlt.trans_le ht.1,
      by change t < Sc.toFrame.Tstar; rw [hT]; exact ht.2⟩
  have hcore : ∀ y : R2, y ∈ TwoScale.flatCore (S.Minv m t) (ell P N1 m) →
      ‖((t, N P N1 m * inner ℝ (S.zeta m t) y, S.Minv m t y) : P3).2.2‖ < Sc.toFrame.ell / 2 :=
    fun y hy ↦ by rw [hell]; exact hy
  obtain ⟨-, hkap, -⟩ := hI t htI
  have hkk : L.kap t * L.kinv t = 1 := hkkI t ⟨(hslab 0 0).1, (hslab 0 0).2⟩
  obtain ⟨hinv, hdet, hζp, -⟩ := hsec2 t ht
  have hkne : L.kap t ≠ 0 := fun h ↦ by rw [h, zero_mul] at hkk; exact zero_ne_one hkk
  have hkinv : L.kinv t = (L.kap t)⁻¹ := eq_inv_of_mul_eq_one_right hkk
  have hz0 : covec (S.Minv m t) (S.p m) ≠ 0 := by
    rw [← hζp]; intro h0
    apply hkne; rw [hkap, h0, norm_zero]; ring
  have henv : ∀ y : R2, y ∈ TwoScale.flatCore (S.Minv m t) (ell P N1 m) →
      P.fBump ((ell P N1 m)⁻¹ • S.Minv m t y) = 1 := fun y hy ↦ by
    rw [SeparatedProduct.envelope_const P.fBump hℓ hfpl _ hy, smul_zero]
    exact hfpl 0 (by simp)
  have hvanV : ∀ y : R2, y ∈ TwoScale.flatCore (S.Minv m t) (ell P N1 m) →
      ∀ n ∈ Finset.range (J k m + 1), n ≠ 0 →
        lvV Y n (t, N P N1 m * inner ℝ (S.zeta m t) y, S.Minv m t y) = 0 := by
    intro y hy n hn hn0
    have h1 := (hflat n (Nat.one_le_iff_ne_zero.2 hn0)).1 _ (hslab _ _) (hcore y hy)
    simpa only [lvV, cascadeLemma_i_sup_closed.aux.c1s_truncLv (Finset.mem_range.1 hn)] using h1
  have hvanΨ : ∀ y : R2, y ∈ TwoScale.flatCore (S.Minv m t) (ell P N1 m) →
      ∀ n ∈ Finset.range (J k m + 1), n ≠ 0 →
        PsiLv L Y n (t, N P N1 m * inner ℝ (S.zeta m t) y, S.Minv m t y) = 0 := by
    intro y hy n hn hn0
    have h1 := (hflat n (Nat.one_le_iff_ne_zero.2 hn0)).2.2.1 _ (hslab _ _) (hcore y hy)
    simpa only [PsiLv, lvW, cascadeLemma_i_sup_closed.aux.c1s_truncLv
        (Finset.mem_range.1 hn)] using h1
  refine ⟨?_, ?_⟩
  · have hsum : layerTheta P N1 k S m Y t x
        = lvV Y 0 (t, N P N1 m * inner ℝ (S.zeta m t) x, S.Minv m t x) := by
      change (∑ n ∈ Finset.range (J k m + 1),
          lvV Y n (t, N P N1 m * inner ℝ (S.zeta m t) x, S.Minv m t x)) = _
      exact Finset.sum_eq_single_of_mem 0 (by simp) (hvanV x hxf)
    rw [hsum, hV0]
    change (S.ramp P N1 k m t * S.Theta m t) * P.F (N P N1 m * inner ℝ (S.zeta m t) x)
        * P.fBump (Sc.toFrame.ell⁻¹ • S.Minv m t x) = _
    rw [hell, henv x hxf, hadm.F_linear _ (le_of_lt hxc)]
    ring
  set Fr : ℝ → ℝ := SeparatedProduct.antiProfile P.F
  have hFr : ∀ s : ℝ, |s| ≤ P.s0 → Fr s = Fr 0 + s ^ 2 / 2 :=
    c2ii_antiProfile_cell hadm.F_smooth hadm.F_odd hadm.F_periodic hadm.F_linear
  set Bc : ℝ := (L.N * L.sigma)⁻¹ * L.kinv t * (S.ramp P N1 k m t * S.OmegaHat P N1 m t)
    with hBc
  have hxc' : |N P N1 m * inner ℝ (covec (S.Minv m t) (S.p m)) x| < P.s0 := by
    rw [← hζp]; exact hxc
  obtain ⟨-, -, -, hpg, -, hlap⟩ := LevelZeroShearStatement.proof (S.M m t) (S.Minv m t) (S.p m)
    (N P N1 m) 1 0 Bc (ell P N1 m) P.s0 P.F Fr P.fBump hinv hdet hz0 hℓ hadm.s0_pos hadm.F_linear
    hFr hfpl t x
    hxf hxc'
  rw [← hζp] at hpg hlap
  have hW0' : lvW Y 0 = SeparatedProduct.sepProd0 (fun τ ↦
      S.ramp P N1 k m τ * S.OmegaHat P N1 m τ) P.F
      (fun a ↦ P.fBump ((ell P N1 m)⁻¹ • a)) := by
    rw [hW0, ← hell]; rfl
  have hΨ0 : ∀ z : P3, PsiLv L Y 0 z = (L.N * L.sigma)⁻¹ * (L.kinv z.1 *
      ((S.ramp P N1 k m z.1 * S.OmegaHat P N1 m z.1) * Fr z.2.1
        * P.fBump ((ell P N1 m)⁻¹ • z.2.2))) := by
    intro z
    change (L.N * L.sigma)⁻¹ * (L.kinv z.1 * CascadeClasses.sAnti (lvW Y 0) z) = _
    rw [hW0', SeparatedProduct.sAnti_sepProd0]
    rfl
  have hloc : Fields.psiOfLevels P N1 k S m (PsiLv L Y) t =ᶠ[𝓝 x]
      fun y ↦ CascadeClasses.natural (N P N1 m) (fun _ ↦ S.zeta m t) (fun _ ↦ S.Minv m t)
        (TwoScale.Psi0 1 Bc (ell P N1 m) Fr P.fBump) (t, y) := by
    refine eventuallyEq_of_mem
        ((TwoScale.isOpen_flatCore _ _).mem_nhds hxf)
        (fun y hy ↦ ?_)
    have hs : Fields.psiOfLevels P N1 k S m (PsiLv L Y) t y
        = PsiLv L Y 0 (t, N P N1 m * inner ℝ (S.zeta m t) y, S.Minv m t y) := by
      change (∑ n ∈ Finset.range (J k m + 1),
          PsiLv L Y n (t, N P N1 m * inner ℝ (S.zeta m t) y, S.Minv m t y)) = _
      exact Finset.sum_eq_single_of_mem 0 (by simp) (hvanΨ y hy)
    rw [hs, hΨ0]
    change _ = 1 * Bc * Fr (N P N1 m * inner ℝ (S.zeta m t) y)
        * P.fBump ((ell P N1 m)⁻¹ • S.Minv m t y)
    rw [hBc]; ring
  have key : 1 * (Bc * N P N1 m ^ 2 * ‖S.zeta m t‖ ^ 2) = S.ramp P N1 k m t * S.Omega m t := by
    rw [hBc, hkinv, ← hkap, hLN, hLσ]
    unfold SkeletonReadout.OmegaHat
    field_simp
  refine ⟨?_, ?_⟩
  · change perpGrad (Fields.psiOfLevels P N1 k S m (PsiLv L Y) t) x = _
    rw [ResidualLocality.perpGrad_congr hloc, hpg, key]
  · change Δ (Fields.psiOfLevels P N1 k S m (PsiLv L Y) t) x = _
    rw [ResidualLocality.laplacian_congr hloc, hlap, key]

end cascadeLemma_ii_closed.aux

open cascadeLemma_ii_closed.aux in
/-- Lemma 5.3 (ii), by Lemma 2.4 and Lemma 5.6 (B) (`c2ii_main`). Under the cascade hypotheses, on
`flatCore ∩ cell` during the window, `layerTheta`, `layerU` and `layerOmega` equal the ramp times
the stage amplitudes in the exact linear, shear and constant forms. -/
theorem cascadeLemma_ii_closed.proof : cascadeLemma_ii_closed := by
  intro W Lc A Cb P B ε Cprime cj CRc
  refine ⟨⟨fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 0⟩,
    ⟨fun _ ↦ le_rfl, fun _ ↦ le_rfl, fun _ ↦ le_rfl, fun _ ↦ le_rfl⟩,
    fun _ ↦ 0, fun _ ↦ le_rfl, 0, ?_⟩
  intro N1 k S hA _ _ _ m _ K Θb Ψb L Minv ah bh Sc Y hyp
  exact c2ii_main hA.skel.admissible hyp

end Cascade

end AffineCore
